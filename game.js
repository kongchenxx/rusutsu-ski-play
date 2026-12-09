'use strict';
/* 留寿都 · Rusutsu —— 思路：存方法，不存结果。
   真实的只有两样：地形高度（国土地理院）和雪道/缆车中心线（OpenStreetMap）。
   雪、树、天空、光影、人、声音，全部由下面的代码现场算出来，没有一张贴图、一段录音。 */
(() => {
const D = self.RUSUTSU;
const $ = id => document.getElementById(id);
const clamp = (v, a, b) => v < a ? a : v > b ? b : v;
const lerp = (a, b, t) => a + (b - a) * t;
const sstep = (a, b, x) => { const t = clamp((x - a) / (b - a), 0, 1); return t * t * (3 - 2 * t); };

// ───────────────────────── 向量 / 矩阵 ─────────────────────────
const add = (a, b) => [a[0] + b[0], a[1] + b[1], a[2] + b[2]];
const sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
const mul = (a, s) => [a[0] * s, a[1] * s, a[2] * s];
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const vlen = a => Math.hypot(a[0], a[1], a[2]);
const norm = a => { const l = vlen(a) || 1; return [a[0] / l, a[1] / l, a[2] / l]; };
function persp(fov, asp, n, f) { const t = 1 / Math.tan(fov / 2), m = new Float32Array(16); m[0] = t / asp; m[5] = t; m[10] = (f + n) / (n - f); m[11] = -1; m[14] = 2 * f * n / (n - f); return m; }
function ortho(r, n, f) { const m = new Float32Array(16); m[0] = 1 / r; m[5] = 1 / r; m[10] = -2 / (f - n); m[14] = -(f + n) / (f - n); m[15] = 1; return m; }
function lookAt(e, t, up) {
  const f = norm(sub(t, e)), r = norm(cross(f, up)), u = cross(r, f), m = new Float32Array(16);
  m[0] = r[0]; m[4] = r[1]; m[8] = r[2]; m[12] = -dot(r, e);
  m[1] = u[0]; m[5] = u[1]; m[9] = u[2]; m[13] = -dot(u, e);
  m[2] = -f[0]; m[6] = -f[1]; m[10] = -f[2]; m[14] = dot(f, e); m[15] = 1;
  return { m, f, r, u };
}
function mmul(a, b) { const o = new Float32Array(16); for (let c = 0; c < 4; c++) for (let r = 0; r < 4; r++) o[c * 4 + r] = a[r] * b[c * 4] + a[4 + r] * b[c * 4 + 1] + a[8 + r] * b[c * 4 + 2] + a[12 + r] * b[c * 4 + 3]; return o; }
function frustum(m) {
  const row = i => [m[i], m[4 + i], m[8 + i], m[12 + i]], r3 = row(3), P = [];
  for (let i = 0; i < 3; i++) { const r = row(i); P.push(r3.map((v, k) => v + r[k]), r3.map((v, k) => v - r[k])); }
  for (const p of P) { const l = Math.hypot(p[0], p[1], p[2]); p[0] /= l; p[1] /= l; p[2] /= l; p[3] /= l; }
  return P;
}
const visible = (P, x, y, z, rad) => { for (const p of P) if (p[0] * x + p[1] * y + p[2] * z + p[3] < -rad) return false; return true; };

// 掷骰子：同一格总是掷出同一个点
function hash2(x, y) { let h = Math.imul(x | 0, 374761393) ^ Math.imul(y | 0, 668265263); h = Math.imul(h ^ (h >>> 13), 1274126177); return ((h ^ (h >>> 16)) >>> 0) / 4294967296; }
function vnoise(x, y) { const i = Math.floor(x), j = Math.floor(y); let fx = x - i, fy = y - j; fx = fx * fx * (3 - 2 * fx); fy = fy * fy * (3 - 2 * fy); return lerp(lerp(hash2(i, j), hash2(i + 1, j), fx), lerp(hash2(i, j + 1), hash2(i + 1, j + 1), fx), fy); }
function fbm(x, y) { let a = .5, s = 0; for (let i = 0; i < 4; i++) { s += a * vnoise(x, y); x = x * 2.03 + 17.1; y = y * 2.03 + 9.7; a *= .5; } return s; }

// ───────────────────────── 地形高度 ─────────────────────────
function decode(g) {
  const s = atob(g.b64), u = new Uint8Array(s.length);
  for (let i = 0; i < s.length; i++) u[i] = s.charCodeAt(i);
  const q = new Uint16Array(u.buffer), h = new Float32Array(q.length), k = (g.max - g.min) / 65535;
  for (let i = 0; i < q.length; i++) h[i] = g.min + q[i] * k;
  g.h = h; g.b64 = null; g.w = (g.nx - 1) * g.cell; g.d = (g.nz - 1) * g.cell;
}
const DET = D.detail, FAR = D.far;
decode(DET); decode(FAR);
const FAR_DROP = 10;   // 远景整体压低一点，盖住近景边缘的接缝
function hGrid(g, x, z) {
  let fx = clamp((x - g.x0) / g.cell, 0, g.nx - 1.001), fz = clamp((z - g.z0) / g.cell, 0, g.nz - 1.001);
  const i = fx | 0, j = fz | 0; fx -= i; fz -= j; const o = j * g.nx + i, h = g.h;
  return (h[o] * (1 - fx) + h[o + 1] * fx) * (1 - fz) + (h[o + g.nx] * (1 - fx) + h[o + g.nx + 1] * fx) * fz;
}
const inDet = (x, z) => x > DET.x0 && x < DET.x0 + DET.w && z > DET.z0 && z < DET.z0 + DET.d;
const hAt = (x, z) => inDet(x, z) ? hGrid(DET, x, z) : hGrid(FAR, x, z) - FAR_DROP;
function nAt(x, z) { const e = 4; return norm([hAt(x - e, z) - hAt(x + e, z), 2 * e, hAt(x, z - e) - hAt(x, z + e)]); }

// ───────────────────────── 规则：雪道在哪、树长在哪 ─────────────────────────
const NX = DET.nx, NZ = DET.nz, CELL = DET.cell;
const pisteD = new Float32Array(NX * NZ).fill(1e9), liftD = new Float32Array(NX * NZ).fill(1e9);
function stamp(dist, pts, reach) {
  for (let s = 0; s + 1 < pts.length; s++) {
    const [ax, az] = pts[s], [bx, bz] = pts[s + 1], dx = bx - ax, dz = bz - az, L2 = dx * dx + dz * dz || 1;
    const i0 = Math.max(0, Math.floor((Math.min(ax, bx) - reach - DET.x0) / CELL)), i1 = Math.min(NX - 1, Math.ceil((Math.max(ax, bx) + reach - DET.x0) / CELL));
    const j0 = Math.max(0, Math.floor((Math.min(az, bz) - reach - DET.z0) / CELL)), j1 = Math.min(NZ - 1, Math.ceil((Math.max(az, bz) + reach - DET.z0) / CELL));
    for (let j = j0; j <= j1; j++) for (let i = i0; i <= i1; i++) {
      const px = DET.x0 + i * CELL - ax, pz = DET.z0 + j * CELL - az, t = clamp((px * dx + pz * dz) / L2, 0, 1);
      const d = Math.hypot(px - dx * t, pz - dz * t), o = j * NX + i; if (d < dist[o]) dist[o] = d;
    }
  }
}
const HALF = { easy: 30, intermediate: 26, advanced: 21, expert: 17, freeride: 12 };
for (const p of D.pistes) { p.hw = HALF[p.diff] || 24; const tmp = new Float32Array(0); stamp(pisteD, p.pts, 70); }
// 每条雪道宽度不同：再按各自半宽修正一遍（存"到雪道边缘的距离"）
{ const edge = new Float32Array(NX * NZ).fill(1e9), one = new Float32Array(NX * NZ);
  for (const p of D.pistes) { one.fill(1e9); stamp(one, p.pts, 70); for (let o = 0; o < one.length; o++) { const e = one[o] - p.hw; if (e < edge[o]) edge[o] = e; } }
  pisteD.set(edge); }
for (const l of D.lifts) stamp(liftD, l.pts, 30);

const mask = new Uint8Array(NX * NZ * 2);          // R = 压过的雪道，G = 森林密度
const forest = new Float32Array(NX * NZ);
for (let j = 0; j < NZ; j++) for (let i = 0; i < NX; i++) {
  const o = j * NX + i, x = DET.x0 + i * CELL, z = DET.z0 + j * CELL, h = DET.h[o];
  const e = pisteD[o], n = nAt(x, z);
  let f = sstep(8, 26, e);                                           // 雪道和道边不长树
  if (liftD[o] < 11) f = 0;                                          // 缆车线下砍出一条通道
  f *= sstep(.9992, .997, n[1]) * .85 + .15 * sstep(430, 520, h);    // 山下平地是农田
  f *= sstep(.34, .5, fbm(x / 420, z / 420) + sstep(380, 700, h) * .25);   // 林间空地
  if (h > 940) f *= .55;
  forest[o] = f;
  mask[o * 2] = 255 * (1 - sstep(-6, 6, e)); mask[o * 2 + 1] = 255 * f;
}

// 树：每格掷一次骰子，不存任何一棵
const TCH = 24, TCX = Math.ceil(NX / TCH), TCZ = Math.ceil(NZ / TCH);
const treeChunks = [], treeX = new Float32Array(NX * NZ).fill(NaN), treeZ = new Float32Array(NX * NZ);
let treeCount = 0, sakuraCount = 0; const sakuraSpots = [];
for (let cj = 0; cj < TCZ; cj++) for (let ci = 0; ci < TCX; ci++) {
  const con = [], bir = [], sak = []; let ymin = 1e9, ymax = -1e9;
  for (let j = cj * TCH; j < Math.min(NZ - 1, (cj + 1) * TCH); j++) for (let i = ci * TCH; i < Math.min(NX - 1, (ci + 1) * TCH); i++) {
    const o = j * NX + i;
    for (let k = 0; k < 2; k++) {                                    // 每格两次机会，林子才够密
      if (hash2(i * 2 + k, j + 7919 * k) > forest[o] * .62) continue;
      const x = DET.x0 + (i + hash2(i + 31 * k, j + 97)) * CELL, z = DET.z0 + (j + hash2(i + 57, j + 13 * k + 5)) * CELL, y = hGrid(DET, x, z);
      const isCon = hash2(i + 211, j + 419 + k) < .25 + .5 * vnoise(x / 500, z / 500) + sstep(600, 900, y) * .2;
      const sc = isCon ? 10 + 15 * hash2(i + 5, j + 3 + k) ** 1.6 * (.8 + .4 * vnoise(x / 90, z / 90)) : 8 + 7 * hash2(i + 5, j + 3 + k);
      (isCon ? con : bir).push(x, y - .3, z, sc, hash2(i + 9, j + 1 + k) * 6.283);
      if (k === 0) { treeX[o] = x; treeZ[o] = z; }
      ymin = Math.min(ymin, y); ymax = Math.max(ymax, y); treeCount++;
    }
    // 不现实的一笔：雪道两边一丛丛冬樱，开在雪里
    const e = pisteD[o];
    if (e > 5 && e < 48 && liftD[o] > 14 && DET.h[o] > 470) {
      const x = DET.x0 + (i + hash2(i + 71, j + 3)) * CELL, z = DET.z0 + (j + hash2(i + 5, j + 71)) * CELL, grove = vnoise(x / 280 + 3.3, z / 280 + 8.1);
      if (grove > .5 && hash2(i * 3 + 1, j * 5 + 2) < .10 + .7 * (grove - .5) * sstep(48, 20, e)) {
        const y = hGrid(DET, x, z); sak.push(x, y - .2, z, 8 + 5 * hash2(i + 13, j + 17), hash2(i + 19, j + 23) * 6.283);
        if (treeX[o] !== treeX[o]) { treeX[o] = x; treeZ[o] = z; } ymin = Math.min(ymin, y); ymax = Math.max(ymax, y); if (sakuraCount++ % 50 === 0) sakuraSpots.push([x, z]);
      }
    }
  }
  if (con.length + bir.length + sak.length) treeChunks.push({ con: new Float32Array(con), bir: new Float32Array(bir), sak: new Float32Array(sak),
    cx: DET.x0 + (ci + .5) * TCH * CELL, cz: DET.z0 + (cj + .5) * TCH * CELL, cy: (ymin + ymax) / 2, rad: TCH * CELL * .75 + (ymax - ymin) / 2 + 12 });
}

// ───────────────────────── WebGL ─────────────────────────
const cv = $('view');
const gl = cv.getContext('webgl2', { antialias: true, alpha: false, powerPreference: 'high-performance' });
if (!gl) { $('load').textContent = '这台设备的浏览器不支持 WebGL2，画面无法启动。'; return; }
// 能存高动态范围就走"先记光、后显影"：泛光、光束、调色都在最后一遍做；不能就退回每个着色器自己显影
const HDR = !!gl.getExtension('EXT_color_buffer_float');

const COMMON = `#version 300 es
${HDR ? '#define HDR 1' : ''}
precision highp float;
uniform vec3 uSun,uSunCol,uZen,uHor,uAmb,uCam;
uniform float uNight,uTime,uFogK,uExp,uPetal;
float hash12(vec2 p){vec3 q=fract(vec3(p.xyx)*.1031);q+=dot(q,q.yzx+33.33);return fract((q.x+q.y)*q.z);}
float vnoise(vec2 p){vec2 i=floor(p),f=fract(p);f=f*f*(3.-2.*f);
  return mix(mix(hash12(i),hash12(i+vec2(1,0)),f.x),mix(hash12(i+vec2(0,1)),hash12(i+vec2(1,1)),f.x),f.y);}
float fbm(vec2 p){float a=.5,s=0.;for(int i=0;i<4;i++){s+=a*vnoise(p);p=p*2.03+17.1;a*=.5;}return s;}
vec3 skyBase(vec3 d){
  float y=max(d.y,0.);
  float s=max(dot(normalize(vec3(d.x,max(d.y,0.),d.z)),uSun),0.);
  // 地平线一圈亮雾：朝太阳那边暖，背着太阳那边冷；往上很快变成深蓝
  vec2 hs=normalize(uSun.xz+1e-4), hd=normalize(d.xz+1e-4); float toward=dot(hs,hd)*.5+.5;
  vec3 hz=uHor*mix(vec3(.72,.84,1.06),vec3(1.05,.98,.92),toward*toward);
  vec3 c=mix(hz,uZen,1.-exp(-y*6.5));
  // 逆光：太阳周围一大圈暖色的散射光，地平线附近更浓
  float low=1.-smoothstep(0.,.35,y);
  c+=uSunCol*(pow(s,4.)*(.02+.07*low)+pow(s,20.)*.16+pow(s,300.)*.8)*(1.-uNight*.8);
  return c;}
vec3 fog(vec3 col,vec3 wp){
  vec3 v=wp-uCam;float d=length(v);v/=d;
  float f=(1.-exp(-d*uFogK))*(1.-.45*smoothstep(700.,1700.,wp.y));     // 高山穿出雾气，轮廓更利
  return mix(col,skyBase(vec3(v.x,.03,v.z)),f);}
#ifdef HDR
vec3 tm(vec3 c){return c*uExp;}
#else
vec3 tm(vec3 c){c*=uExp;c=(c*(2.51*c+.03))/(c*(2.43*c+.59)+.14);return pow(clamp(c,0.,1.),vec3(1./2.2));}
#endif
// 太阳在前方时，光穿过细小雪粒向前散射（Henyey-Greenstein）
float hg(float c,float g){float g2=g*g;return (1.-g2)/pow(1.+g2-2.*g*c,1.5)*.0796;}
float pcf(highp sampler2DShadow S,vec3 s){float k=0.;vec2 t=vec2(1./2048.);
  k+=texture(S,vec3(s.xy+t*vec2(-.7,-.7),s.z-.0012));k+=texture(S,vec3(s.xy+t*vec2(.7,-.7),s.z-.0012));
  k+=texture(S,vec3(s.xy+t*vec2(-.7,.7),s.z-.0012));k+=texture(S,vec3(s.xy+t*vec2(.7,.7),s.z-.0012));return k*.25;}
`;
function shader(type, src) { const s = gl.createShader(type); gl.shaderSource(s, src); gl.compileShader(s); if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(s) + '\n' + src.split('\n').map((l, i) => (i + 1) + ': ' + l).join('\n')); return s; }
function program(vs, fs) {
  const p = gl.createProgram(); gl.attachShader(p, shader(gl.VERTEX_SHADER, COMMON + vs)); gl.attachShader(p, shader(gl.FRAGMENT_SHADER, COMMON + fs));
  gl.linkProgram(p); if (!gl.getProgramParameter(p, gl.LINK_STATUS)) throw new Error(gl.getProgramInfoLog(p));
  const u = {}, n = gl.getProgramParameter(p, gl.ACTIVE_UNIFORMS);
  for (let i = 0; i < n; i++) { const a = gl.getActiveUniform(p, i); u[a.name] = gl.getUniformLocation(p, a.name); }
  return { p, u };
}

// —— 雪地：每个像素自己算颜色 ——
const terrainP = program(`
layout(location=0) in vec3 aP; layout(location=1) in vec3 aN;
uniform mat4 uVP; out vec3 vP; out vec3 vN;
void main(){vP=aP;vN=aN;gl_Position=uVP*vec4(aP,1.);}`, `
in vec3 vP; in vec3 vN; out vec4 o;
uniform sampler2D uMask,uShade,uLamp; uniform highp sampler2DShadow uSh; uniform float uLights,uTreeD;
uniform mat4 uShM; uniform vec4 uRect; uniform float uFar,uShR; uniform vec4 uRider;
void main(){
  vec3 N=normalize(vN); float dist=length(vP-uCam); vec2 q=vP.xz;
  vec2 uv=(q-uRect.xy)*uRect.zw;
  float piste=0.,forest=0.,shade=1.,water=0.;
  if(uFar>.5){
    if(uv.x>.012&&uv.x<.988&&uv.y>.012&&uv.y<.988) discard;
    forest=smoothstep(1250.,800.,vP.y)*smoothstep(.9994,.992,N.y)*smoothstep(.3,.5,vnoise(q*.0035)+.25);
    water=step(.99995,N.y)*step(vP.y,82.);
  }else{
    vec2 m=texture(uMask,uv).rg; piste=m.r; forest=m.g; shade=texture(uShade,uv).r;
  }
  // 雪面细节：近处才算
  float nearF=1.-smoothstep(40.,350.,dist), bump=mix(1.,.35,piste), e=.3;
  float n0=fbm(q*.4),n1=fbm(q*.4+vec2(e,0.)),n2=fbm(q*.4+vec2(0.,e));
  N=normalize(N+vec3(n0-n1,0.,n0-n2)*.85*bump*nearF);
  float trk=0.;                                                            // 别人留下的旧板痕：噪声的等值线就是一条条弯来弯去的线，雪道上密、道外少而深
  if(uFar<.5&&dist<140.){
    for(int k=0;k<3;k++){float fk=float(k), sc=.035+.022*fk;
      vec2 qk=q*sc+vec2(fk*17.3,fk*5.1); float a0=vnoise(qk),ax=vnoise(qk+vec2(.02,0.)),az=vnoise(qk+vec2(0.,.02));
      vec2 gr=vec2(ax-a0,az-a0)/.02*sc; float L=a0*4., dl=abs(fract(L)-.5)/(4.*max(length(gr),1e-4));   // 到最近一条线的距离（米）
      float seg=smoothstep(.5,.62,vnoise(q*.03+fk*9.1+vec2(floor(L)*3.7)))*step(.35,hash12(vec2(floor(L),fk)));   // 线是一段一段的，不是到处都有
      float w=mix(.13,.24,1.-piste)+.04*fk;
      float g=smoothstep(w,w*.3,dl)*seg*mix(.5,1.,piste);
      float lip=smoothstep(w*1.9,w*1.2,dl)*(1.-smoothstep(w,w*.55,dl))*seg;
      vec2 gd=gr/max(length(gr),1e-4)*sign(fract(L)-.5);                    // 槽壁朝哪边：一边迎光一边背光
      N=normalize(N+vec3(gd.x,0.,gd.y)*(g*.28-lip*.15)*(1.-smoothstep(40.,140.,dist)));
      trk=max(trk,g);}
    trk*=1.-smoothstep(60.,140.,dist);}
  float nf=1.-smoothstep(5.,45.,dist);                                    // 脚下的风纹和雪面小起伏
  if(nf>0.){vec2 qq=q*1.7; float m0=vnoise(qq*vec2(1.,2.)),m1=vnoise((qq+vec2(.12,0.))*vec2(1.,2.)),m2=vnoise((qq+vec2(0.,.12))*vec2(1.,2.));
    N=normalize(N+vec3(m0-m1,0.,m0-m2)*1.0*nf*bump);}
  float gf=1.-smoothstep(2.,16.,dist), grain=0.;                          // 贴地看时的雪粒：很细的颗粒起伏，小坑里发蓝
  if(gf>0.){vec2 qg=q*9.; float g0=vnoise(qg),g1=vnoise(qg+vec2(.1,0.)),g2=vnoise(qg+vec2(0.,.1)); grain=g0;
    N=normalize(N+vec3(g0-g1,0.,g0-g2)*1.1*gf);}
  float cord=(sin((q.x+q.y)*18.)*.5+.5)*(1.-trk);                       // 压雪车留下的细条纹
  float ndl=dot(N,uSun);
  float dif=clamp((ndl+.12)/1.12,0.,1.);
  float sh=1.-forest*.42, shFade=1.;
  if(uFar<.5){
    vec4 sp=uShM*vec4(vP+N*.25,1.); vec3 s=sp.xyz*.5+.5;
    if(s.x>.01&&s.x<.99&&s.y>.01&&s.y<.99&&s.z<1.){
      shFade=smoothstep(uShR*.7,uShR*.98,dist); sh=mix(pcf(uSh,s),sh,shFade);
    }
  }
  float lit=dif*shade*sh;
  vec3 alb=mix(vec3(.90,.93,.97),vec3(.95,.96,.98),piste)*(1.-.02*piste*cord*(1.-smoothstep(6.,45.,dist)));
  float ny0=normalize(vN).y, rk=smoothstep(.80,.62,ny0+(fbm(q*.013)-.5)*.16)*(1.-piste);   // 陡坡上挂不住雪：露出深色岩石，被雪沟一道道切开（只改颜色，不动高度）
  if(rk>0.){float streak=fbm(vec2(q.x*.045+q.y*.02,vP.y*.11)); rk*=smoothstep(.35,.62,streak+.15*(1.-ny0));
    alb=mix(alb,vec3(.16,.15,.15)*(.65+.5*fbm(q*.09)),rk*.9);}
  // 阴影里的雪只有天光照着：天是蓝的，影子就是深蓝；朝天的面更蓝，侧面掺一点地面反光
  vec3 amb=uAmb*mix(.50,1.,N.y*.5+.5)*(1.-trk*.12);
  vec3 col=alb*(uSunCol*lit+amb);
  col+=alb*uAmb*vec3(.02,.045,.12)*(1.-lit)*(1.-uNight);              // 雪的次表面散射：影子底下透出冷蓝
  // 落在雪面上的樱花瓣：近处一片片的粉点
  if(uFar<.5&&dist<90.){vec2 pc=q*2.6; vec2 pi=floor(pc); float ph=hash12(pi+19.7);
    if(ph>1.-.11*uPetal){vec2 pf=fract(pc)-.5-(vec2(hash12(pi+3.),hash12(pi+8.))-.5)*.5; float an=ph*40.; pf=mat2(cos(an),sin(an),-sin(an),cos(an))*pf;
      float pm=smoothstep(.14,.08,length(pf*vec2(1.,1.9)))*(1.-smoothstep(40.,90.,dist));
      col=mix(col,vec3(1.,.55,.68)*(uSunCol*lit*.7+uAmb*1.2+vec3(.12,.04,.06)),pm*.9);}}
  // 雪粒闪光
  vec3 V=normalize(uCam-vP),H=normalize(V+uSun);
  vec2 g=floor(q*22.); float r=hash12(g);
  vec3 rn=normalize(N+(vec3(hash12(g+3.1),hash12(g+7.7),hash12(g+1.3))-.5)*1.3);
  float dotm=smoothstep(.32,.08,length(fract(q*22.)-.5));                      // 每格一粒圆的，不是一块方的
  col+=uSunCol*pow(max(dot(rn,H),0.),90.)*step(.6,r)*dotm*lit*(1.-smoothstep(8.,60.,dist))*6.;
  vec2 g3=floor(q*5.); float r3=hash12(g3+41.); vec3 rn3=normalize(N+(vec3(hash12(g3+1.9),hash12(g3+6.2),hash12(g3+3.4))-.5)*1.4);   // 中景一层大一点的冰晶：二三十米外还能看到一闪一闪
  col+=uSunCol*pow(max(dot(rn3,H),0.),220.)*step(.82,r3)*smoothstep(.12,.0,length(fract(q*5.)-.5-(vec2(hash12(g3+8.),hash12(g3+2.))-.5)*.6))*lit*smoothstep(4.,12.,dist)*(1.-smoothstep(40.,140.,dist))*14.;
  if(uLights>0.&&uFar<.5){float lm=texture(uLamp,uv).r*uLights; col+=vec3(1.,.8,.55)*pow(max(dot(rn,normalize(V+vec3(0.,1.,0.))),0.),60.)*step(.7,r)*dotm*lm*(1.-smoothstep(6.,40.,dist))*3.;}   // 夜里灯下的雪也闪
  vec2 g2=floor(q*61.); float r2=hash12(g2); vec3 rn2=normalize(N+(vec3(hash12(g2+5.1),hash12(g2+2.7),hash12(g2+9.3))-.5)*1.6);   // 更细一层的冰晶，只在脚边
  col+=uSunCol*pow(max(dot(rn2,H),0.),140.)*step(.55,r2)*smoothstep(.3,.05,length(fract(q*61.)-.5))*lit*(1.-smoothstep(2.,10.,dist))*6.;
  col*=1.-gf*(.5-grain)*.10*vec3(1.,.97,.9);
  col+=uSunCol*pow(max(dot(N,H),0.),24.)*lit*.10;
  // 逆光的雪面：贴着地面看向太阳时，雪面像镜子一样泛起一层亮光
  float fr=.03+.97*pow(1.-max(dot(N,V),0.),5.);
  col+=uSunCol*pow(max(dot(reflect(-V,N),uSun),0.),14.)*fr*lit*(.45+.5*bump*nearF);
  // 远处的林子：不画树，只把雪面染成林色
  if(uFar<.5) col+=alb*vec3(1.,.68,.40)*texture(uLamp,uv).r*2.4*uLights;   // 夜滑灯下暖黄的一圈
  float ft=forest*(uFar>.5?1.:smoothstep(uTreeD*.75,uTreeD*.985,dist));
  vec3 fc=vec3(.10,.125,.12)*(uSunCol*dif*shade*.7+uAmb*1.1);
  col=mix(col,mix(fc,col,.30),ft*(.55+.45*vnoise(q*.11)));
  // 高山的雪被低太阳染成粉金色（羊蹄山那一片）
  float peak=smoothstep(1000.,1500.,vP.y)*(1.-uNight)*smoothstep(.45,.05,uSun.y);
  col=mix(col,col*vec3(1.3,.78,.86)+uSunCol*vec3(.45,.14,.2)*dif,peak);
  if(water>.5){col=mix(vec3(.02,.05,.09),skyBase(reflect(-V,vec3(0,1,0))),.55);}
  if(uRider.w>0.){vec2 rd=vP.xz-uRider.xz; float cs=exp(-dot(rd,rd)/.35)*uRider.w*smoothstep(1.2,0.,abs(vP.y-uRider.y)); col*=1.-cs;}   // 板下面的接触阴影，夜里灯下也有
  col*=mix(vec3(.80,.86,.95),vec3(1.),smoothstep(1.5,26.,dist)*.9+.1*lit);   // 镜头脚下的雪压暗一点、偏冷：前景有分量，人和远处更亮
  o=vec4(tm(fog(col,vP)),1.);
}`);

// —— 天空 ——
const skyP = program(`
layout(location=0) in vec2 aP; uniform vec3 uCF,uCR,uCU; uniform vec2 uTan; out vec3 vD;
void main(){vD=uCF+uCR*aP.x*uTan.x+uCU*aP.y*uTan.y;gl_Position=vec4(aP,1.,1.);}`, `
in vec3 vD; out vec4 o; uniform float uCloud,uCu,uAur,uFire,uBow,uHalo,uMetK; uniform vec3 uMetA,uMetB;
void main(){
  vec3 d=normalize(vD); vec3 c=skyBase(d);
  float s=dot(d,uSun);
  if(uBow>0.&&d.y>0.){                                                 // 彩虹：背对太阳 42° 一圈，外红内紫；51° 还有一道淡的副虹
    float a=degrees(acos(clamp(dot(d,-uSun),-1.,1.)));
    vec3 bow=vec3(exp(-pow((a-42.1)/.75,2.)),exp(-pow((a-41.2)/.75,2.)),exp(-pow((a-40.3)/.8,2.)));
    bow+=vec3(exp(-pow((a-50.2)/1.1,2.)),exp(-pow((a-51.2)/1.1,2.)),exp(-pow((a-52.2)/1.1,2.)))*.35;
    c=c*(1.-.12*smoothstep(42.5,44.,a)*smoothstep(51.,49.5,a)*uBow)+bow*uSunCol*.11*uBow*smoothstep(0.,.08,d.y)*(1.-uNight);}
  if(uHalo>0.){                                                        // 22° 日晕和两边的幻日：冷空气里的冰晶折出来的
    float a=degrees(acos(clamp(s,-1.,1.)));
    vec3 ring=vec3(1.15,.95,.8)*exp(-pow((a-22.2)/.7,2.))+vec3(.6,.75,1.)*exp(-pow((a-23.4)/1.4,2.))*.5;
    vec3 hs=normalize(vec3(uSun.x,0.,uSun.z)), hr=cross(hs,vec3(0,1,0)); float de=d.y-uSun.y;
    for(int k=0;k<2;k++){float sg=k==0?1.:-1.; vec3 dog=normalize(hs*cos(.401)+hr*sg*sin(.401)+vec3(0.,uSun.y,0.));
      float q=acos(clamp(dot(d,dog),-1.,1.)); ring+=vec3(1.3,1.05,.8)*exp(-q*q/.0004)*2.;}
    c+=ring*uSunCol*.08*uHalo*(1.-uNight);}
  c+=uSunCol*smoothstep(.99935,.9998,s)*5.*(1.-uNight)+vec3(1.6,1.7,1.9)*smoothstep(.99965,.9999,s)*uNight;
  if(uCu>0.&&d.y>-.03&&d.y<.42){                                     // 积云：贴着地平线一座座堆起来，顶上被太阳照亮，底下发灰蓝，靠太阳那边镶银边
    vec2 hd2=normalize(d.xz+1e-5); float el=d.y, grp=fbm(hd2*1.4+vec2(7.,3.1));     // 用方向向量取噪声，绕一圈没有接缝
    float top=.05+.32*smoothstep(.38,.85,grp);
    float bl=fbm(hd2*7.+vec2(el*9.,uTime*.002))*.65+fbm(hd2*22.+vec2(0.,el*26.))*.35;
    float edge=el-top+(bl-.5)*.16*(.5+el*4.);
    float cu=smoothstep(.01,-.025,edge)*smoothstep(.34,.5,grp)*smoothstep(-.03,.02,el);
    float lit=smoothstep(-.02,top,el+(bl-.5)*.05), tw=pow(max(s,0.),3.);
    vec3 ccu=mix(uAmb*1.05+uSunCol*.06,uSunCol*(.55+.35*lit)+uAmb*.55,lit*lit)*(1.+tw*.6);
    ccu+=uSunCol*pow(max(s,0.),10.)*smoothstep(-.03,.0,edge)*2.5;          // 逆光的云边透亮
    if(uFire>0.) ccu=mix(ccu,mix(vec3(.7,.2,.3),vec3(1.8,.6,.2),tw)*(.4+.8*lit),uFire*.8);
    c=mix(c,ccu,cu*uCu*.95);}
  if(d.y>.005){
    vec2 p=d.xz/(d.y+.11); p=vec2(p.x*.32+p.y*.1,p.y);
    vec2 wnd=vec2(uTime*.006,0.); float c0=fbm(p*1.25+wnd)*.75+fbm(p*4.+3.)*.25;
    vec2 sd=vec2(uSun.x*.32+uSun.z*.1,uSun.z); sd=sd/max(length(sd),1e-3)*.09;      // 朝太阳挪一点再取一次：那边云更厚，这一块就在自己的影子里
    float c1=fbm((p+sd)*1.25+wnd)*.75+fbm((p+sd)*4.+3.)*.25;
    float cl=smoothstep(.47-.12*exp(-d.y*9.),.8,c0)*smoothstep(.0,.16,d.y)*uCloud;   // 低空云更多，堆成云带
    float self=clamp(.62-(c1-c0)*5.5-smoothstep(.55,.85,c0)*.35,0.,1.);             // 云团鼓起来：迎光的一面亮，背光的底部发灰蓝
    float fw=pow(max(s,0.),6.);
    vec3 cc=mix(uAmb*.85+uSunCol*.06,uSunCol*(.42+.5*fw)+uAmb*.75,self);
    cc+=uSunCol*pow(max(s,0.),18.)*(1.-cl)*2.2;                    // 太阳旁边的云：薄边透光，镶一圈金边
    if(uFire>0.){                                                   // 火烧云：太阳在地平线附近时，云从下面被烧成橙红，背着太阳那边是粉紫
      float tw=dot(normalize(d.xz+1e-4),normalize(uSun.xz+1e-4))*.5+.5;
      vec3 fc=mix(vec3(.85,.22,.32),vec3(1.9,.62,.18),tw*tw)*(1.1+1.4*pow(max(s,0.),3.));
      cl=min(1.,cl*(1.+uFire*.7)); cc=mix(cc,fc*(.5+.5*smoothstep(.2,.8,cl)),uFire);}
    c=mix(c,cc,cl*.85);
    if(uAur>0.){                                                    // 极光：北边天上一层层垂下来的光帘，底边亮绿、上面泛紫
      float az=atan(d.x,-d.z), el=d.y; vec3 acc=vec3(0.);
      for(int i=0;i<3;i++){float fi=float(i);
        float base=.13+.09*fi+.05*sin(az*2.3+uTime*.04+fi*2.1)+.05*(fbm(vec2(az*1.7+fi*5.,uTime*.015))-.5);
        float h=el-base, cur=smoothstep(-.015,.01,h)*exp(-max(h,0.)*(9.-fi*2.))*(.35+.65*smoothstep(.25,.75,fbm(vec2(az*2.2-uTime*.02,fi*3.))));
        float ray=.7+.3*sin(az*(37.+fi*11.)+fbm(vec2(az*9.,uTime*.08+fi))*9.)*fbm(vec2(az*20.,fi));
        acc+=cur*ray*smoothstep(1.9,.4,abs(az))*(vec3(.10,1.,.45)*(1.-smoothstep(0.,.16,h))+vec3(.45,.15,.7)*smoothstep(.08,.3,h)*.5)*(1.-fi*.25);}
      c+=acc*uAur*.38*(1.-cl*.85);}
    if(uMetK>0.){vec3 ab=uMetA-uMetB; float t=clamp(dot(d-uMetB,ab)/dot(ab,ab),0.,1.); float dd=length(d-mix(uMetB,uMetA,t));   // 流星
      c+=vec3(1.4,1.5,1.9)*(smoothstep(.004,.0,dd)*3.+exp(-dd*dd/.00008)*.6)*t*t*uMetK*(1.-cl);}
    vec2 g=d.xz/(d.y+.35)*170.; float h=hash12(floor(g));
    c+=step(.9965,h)*smoothstep(.45,0.,length(fract(g)-.5))*uNight*(1.-cl)*h*2.2;
  }
  o=vec4(tm(c),0.);                                                   // alpha=0 记作"这里是天"，后面算光束用
}`);

// —— 树（实例化） ——
const TREE_VS = `
layout(location=0) in vec3 aP; layout(location=1) in vec3 aN; layout(location=2) in float aK;
layout(location=3) in vec4 iP; layout(location=4) in float iR;
uniform mat4 uVP; uniform vec2 uLod; uniform float uNear,uLights; uniform sampler2D uShade,uLamp; uniform vec4 uRect;
out vec3 vP; out vec3 vN; out float vK; out float vS; out float vR; out float vH; out float vL;
void main(){
  float c=cos(iR),s=sin(iR); mat2 R=mat2(c,s,-s,c);
  float sc=iP.w*(1.-smoothstep(uLod.x,uLod.y,distance(iP.xyz,uCam)));   // 近处的树不再缩小消失：镜头碰撞已经把镜头挡在树外
  vec3 p=aP;
  if((aK>.5&&aK<2.5)||(aK>4.5&&aK<5.5)){                              // 云杉：每棵树的轮廓都不一样——有的瘦高像尖塔，有的宽，一边枝长一边枝短，雪团鼓得高低不齐
    float sd=fract(iR*13.17), sd2=fract(iR*5.71), ang=atan(aP.z,aP.x);
    float wob=1.+.14*sin(ang*2.+sd*30.+aP.y*6.)*sin(aP.y*10.+sd2*20.)+.08*sin(ang*3.+aP.y*17.+sd*50.)+.10*cos(ang+sd2*6.283);
    float shape=mix(.72,1.15,sd2)*(1.+.22*sin(aP.y*4.5+sd*9.));
    p.xz*=wob*shape;}
  if(aK<5.5) p.y*=mix(.88,1.18,fract(iR*2.93));
  p.xz=R*p.xz; vec3 n=aN; n.xz=R*n.xz;
  float lean=(fract(iR*3.7)-.5)*.06; p.x+=p.y*lean;                    // 每棵树都歪一点
  vP=iP.xyz+p*sc; vN=n; vK=aK; vR=fract(iR*7.31); vH=aP.y;
  vS=texture(uShade,(iP.xz-uRect.xy)*uRect.zw).r; vL=texture(uLamp,(iP.xz-uRect.xy)*uRect.zw).r*uLights;
  gl_Position=uVP*vec4(vP,1.);}`;
const treeP = program(TREE_VS, `
in vec3 vP; in vec3 vN; in float vK; in float vS; in float vR; in float vH; in float vL; out vec4 o;
uniform highp sampler2DShadow uSh; uniform mat4 uShM; uniform float uShR; uniform vec4 uFoc;
void main(){
  if(uFoc.w>0.){ vec3 cf=uFoc.xyz-uCam; float L=length(cf), t=dot(vP-uCam,cf)/(L*L), sd=length(vP-uCam-cf*clamp(t,0.,1.));   // 挡在镜头和人中间的树枝：网点式变透明，人始终看得见
    if(t>0.&&t<1.-.8/L&&sd<1.7){ float k=smoothstep(1.7,.6,sd), dth=fract(dot(floor(gl_FragCoord.xy),vec2(.5,.25))+.125*mod(floor(gl_FragCoord.y),2.)); if(dth<k*.85) discard; } }
  vec3 N=normalize(vN); vec3 alb; float snow=0.,needle=0.;
  vec3 green=vec3(.022,.040,.030)*(.75+.5*vR);
  if(vK<.5) alb=vec3(.10,.075,.06);
  else if(vK<2.5){                                                   // 每层枝条的上面：压着一层厚雪，外缘露出针叶
    float nz=vnoise(vP.xz*2.3+vP.y*1.7)+.5*vnoise(vP.xz*7.+vP.y*5.)-.75;
    snow=smoothstep(.10,.34,vK-1.+nz*.45)*smoothstep(-.55,.1,N.y+nz*.3); needle=1.-snow;
    vec2 lq=vP.xz*1.1+vec2(vP.y*1.3,-vP.y*.9); float l0=vnoise(lq)+.5*vnoise(lq*2.7),l1=vnoise(lq+vec2(.15,0.))+.5*vnoise((lq+vec2(.15,0.))*2.7),l2=vnoise(lq+vec2(0.,.15))+.5*vnoise((lq+vec2(0.,.15))*2.7);
    N=normalize(N+vec3(l0-l1,0.,l0-l2)*2.2*snow);                       // 雪团一坨坨鼓起来，不是平的面片
    alb=mix(green,vec3(.92,.94,.98),snow);}
  else if(vK<3.5) alb=mix(vec3(.74,.72,.68),vec3(.2,.18,.17),step(.72,vnoise(vec2(vP.y*5.,vR*40.))));
  else if(vK<4.5) alb=vec3(.27,.22,.20);
  else if(vK<5.5){alb=green*.62; needle=1.;}
                           // 枝条底面：照不到雪也照不到天
  else {                                                               // 樱花：深浅两种粉，顶上落一层薄雪
    float f=vnoise(vP.xz*1.3+vP.y*2.1)*.65+vnoise(vP.xz*5.+vP.y*4.)*.35;
    alb=mix(vec3(.86,.36,.52),vec3(1.,.78,.86),f);
    snow=smoothstep(.55,.9,N.y)*smoothstep(.45,.7,f)*.6; alb=mix(alb,vec3(.95,.95,.98),snow); needle=2.;}
  if(needle>.5&&needle<1.5) alb*=.65+.7*vnoise(vec2(dot(vP.xz,vec2(.7,.7))*9.,vP.y*14.));   // 针叶一簇簇的明暗，不是一块平涂的绿
  float ao=mix(.45,1.,smoothstep(.0,.75,vH));                         // 越靠下、越往里，越暗
  float sh=1.; float dist=distance(vP,uCam);
  if(dist<uShR){vec4 sp=uShM*vec4(vP+N*.35,1.);vec3 s=sp.xyz*.5+.5;
    if(s.x>.01&&s.x<.99&&s.y>.01&&s.y<.99&&s.z<1.) sh=mix(pcf(uSh,s),1.,smoothstep(uShR*.7,uShR*.98,dist));}
  float ndl=dot(N,uSun),dif=clamp(ndl*.85+.15,0.,1.)*vS*sh;
  vec3 col=alb*(uSunCol*dif*.9+uAmb*(.45+.55*max(N.y,0.))*ao);
  col+=alb*uAmb*vec3(.03,.07,.18)*snow*(1.-dif);                      // 树上雪的影子也是蓝的
  // 逆光：雪的轮廓和针叶边缘被太阳从背后点亮
  vec3 V=normalize(uCam-vP); float rim=pow(1.-abs(dot(N,V)),3.), fw=hg(dot(-V,uSun),.6);
  if(needle>1.5){col+=uSunCol*vec3(1.,.42,.55)*(fw*1.6+.06)*vS*sh*(1.-uNight)*(.35+rim);   // 花瓣透光：逆光时整团花发亮
    col+=vec3(1.,.45,.6)*(uAmb.b*.9+.08)*(.6+.4*max(N.y,0.));}       // 风格化：花自己带一点粉光，阴影里也不发灰
  else col+=uSunCol*fw*rim*vS*sh*(snow*1.3+needle*vec3(.35,.55,.18)*.18)*(1.-uNight);
  col+=alb*vec3(1.,.68,.40)*vL*1.8*(.4+.6*smoothstep(.2,.0,vH-.5)); // 夜灯照亮树的下半截
  o=vec4(tm(fog(col,vP)),1.);
}`);
const treeDepthP = program(TREE_VS, `void main(){}`);

// —— 盒子和椭球（人、缆车、塔架都用它拼） ——
const SHAPE_VS = `
layout(location=0) in vec3 aP; layout(location=1) in vec3 aN;
layout(location=3) in vec4 i0; layout(location=4) in vec4 i1; layout(location=5) in vec4 i2; layout(location=6) in vec4 i3; layout(location=7) in vec4 iC;
uniform mat4 uVP; out vec3 vP; out vec3 vN; out vec4 vC;
void main(){
  vec4 w=mat4(i0,i1,i2,i3)*vec4(aP,1.); vP=w.xyz; vC=iC;
  vN=i0.xyz*aN.x/dot(i0.xyz,i0.xyz)+i1.xyz*aN.y/dot(i1.xyz,i1.xyz)+i2.xyz*aN.z/dot(i2.xyz,i2.xyz);
  gl_Position=uVP*w;}`;
const shapeP = program(SHAPE_VS, `
in vec3 vP; in vec3 vN; in vec4 vC; out vec4 o;
void main(){
  if(vC.a>1.5){o=vec4(tm(fog(vC.rgb*(vC.a-1.)*1.6,vP)),1.);return;}
  vec3 N=normalize(vN);
  float dif=clamp(dot(N,uSun)*.65+.35,0.,1.);
  vec3 col=vC.rgb*(uSunCol*dif*.9+uAmb*(.6+.4*N.y));
  vec3 V=normalize(uCam-vP); col+=uSunCol*pow(max(dot(N,normalize(V+uSun)),0.),30.)*.12*vC.a;
  o=vec4(tm(fog(col,vP)),1.);
}`);
const shapeDepthP = program(SHAPE_VS, `void main(){}`);
// —— 人：每帧按关节位置"放样"出一整张光滑的网格（腿、躯干、胳膊都是连续的，不是一节节） ——
const BODY_VS = `layout(location=0) in vec3 aP; layout(location=1) in vec3 aN; layout(location=2) in vec4 aC;
uniform mat4 uVP; out vec3 vP; out vec3 vN; out vec4 vC; void main(){vP=aP;vN=aN;vC=aC;gl_Position=uVP*vec4(aP,1.);}`;
const BODY_FS = `
in vec3 vP; in vec3 vN; in vec4 vC; out vec4 o;
uniform highp sampler2DShadow uSh; uniform mat4 uShM; uniform float uRL;
void main(){
  vec3 N=normalize(vN), V=normalize(uCam-vP); if(dot(N,V)<0.) N=-N;
  vec4 sp=uShM*vec4(vP+N*.03,1.); vec3 s=sp.xyz*.5+.5; float sh=1.;
  if(s.x>.01&&s.x<.99&&s.y>.01&&s.y<.99&&s.z<1.) sh=mix(.35,1.,pcf(uSh,s));
  float ndl=dot(N,uSun), dif=clamp(ndl*.8+.2,0.,1.)*sh;
  float gl=fract(vC.a), soft=1.-gl;
  vec3 col=vC.rgb*(uSunCol*dif*.95+uAmb*(.55+.45*N.y)+uAmb*vec3(.10,.10,.12)*(1.-N.y));   // 雪地反光从下面照上来
  col+=uSunCol*pow(max(dot(N,normalize(V+uSun)),0.),mix(8.,60.,gl))*mix(.02,.35,gl)*sh;   // 面料只有一点点光泽，头盔雪镜亮
  col+=uSunCol*hg(dot(-V,uSun),.5)*pow(1.-max(dot(N,V),0.),3.)*.5*soft*(1.-uNight);     // 逆光时衣服的绒边
  col+=vC.rgb*vec3(1.,.68,.40)*uRL*2.2*(.45+.55*max(N.y,0.));             // 夜滑灯照在人身上
  if(vC.a>=2.) col=vC.rgb*(uSunCol*.2+uAmb*.3)+uSunCol*pow(max(dot(reflect(-V,N),uSun),0.),40.)*1.5+skyBase(reflect(-V,N))*(.22+vC.rgb*1.5);   // 镜面雪镜：反射天空
  o=vec4(tm(fog(col,vP)),1.);
}`;
const bodyP = program(BODY_VS, BODY_FS);
const bodyDepthP = program(BODY_VS, `void main(){}`);
// —— 人：MakeHuman 的 CC0 真人体型 + 骨骼权重，外面套雪服（tools/build_rider.py 生成 rider.js）。显卡上做骨骼蒙皮 ——
const RIDER_VS = `layout(location=0) in vec3 aP; layout(location=1) in vec3 aN; layout(location=2) in vec4 aC; layout(location=3) in uvec4 aB; layout(location=4) in vec4 aW;
uniform mat4 uVP; uniform mat4 uB[18]; uniform float uFl; out vec3 vP; out vec3 vN; out vec4 vC; out vec3 vRest; out float vJ;
void main(){vec3 rp=aP; if(aC.a<.12&&uFl>0.) rp+=aN*sin(dot(aP,vec3(41.,23.,31.))+uTime*(11.+uFl*9.))*.006*uFl*(.6+.4*sin(aP.y*9.+uTime*3.));   // 宽松衣服被风吹得抖
  mat4 m=uB[aB.x]*aW.x+uB[aB.y]*aW.y+uB[aB.z]*aW.z+uB[aB.w]*aW.w; vec4 p=m*vec4(rp,1.); vP=p.xyz; vN=mat3(m)*aN; vJ=aC.a>5.?1.:0.; vC=vec4(aC.rgb,aC.a>5.?aC.a-10.:aC.a); vRest=aP; gl_Position=uVP*p;}`;
// 人身上外套和裤子的分界按每个像素在静止姿势里的高度来切：衣摆是一条干净的线，不是三角形的锯齿或颜色渐变
const RIDER_FS = BODY_FS.replace('in vec4 vC; out vec4 o;', 'in vec4 vC; in vec3 vRest; in float vJ; out vec4 o; uniform vec4 uJk,uPt,uJ2,uDs,uArm; uniform float uHem;')
  .replace('void main(){', `void main(){ vec4 vC=vC; if(vJ>.999){ float hl=uHem-.005*cos(atan(vRest.x,vRest.z)); vC=uPt; if(vRest.y>hl){ vC=uJk; float ax=abs(vRest.x), d=uDs.x;   // 外套拼色，全部按静止姿势的位置逐像素切，边是干净的直线
      if(d<.5){} else if(d<1.5){ if(vRest.y>uDs.y) vC=uJ2; }                                   // 1 上下拼：胸线以上（肩、袖子上半）换色
      else if(d<2.5){ vec2 q=vec2(ax,vRest.y)-uArm.xy; if(dot(q,uArm.zw)>.05&&q.x*uArm.w-q.y*uArm.z<.065) vC=uJ2; }                                         // 2 撞色袖
      else if(d<3.5){ if(vRest.y+vRest.x*.55>uDs.y) vC=uJ2; }                                    // 3 斜拼：一道斜线从一边肩膀划到另一边腰
      else { if(vRest.y<uDs.y||abs(vRest.y-uDs.y-.16)<.022) vC=uJ2; } }                          // 4 下摆拼色 + 胸口一道细条
    else if(uDs.z>.5&&vRest.x*sign(uDs.z)>0.&&abs(vRest.z-.02)<.028&&abs(vRest.x)>.10) vC=uJ2; }`);
const riderP = program(RIDER_VS, RIDER_FS), riderDepthP = program(RIDER_VS, `void main(){}`);
// 单板：板身有腰（sidecut）、中间微微拱起（camber）、板头板尾翘起（rocker），顶面印着图案；固定器有底板、高背、两条绑带
// 板自己的坐标：x 沿板（+ 板头），y 向上，z 朝脚尖。颜色编号 10 板底 11/12 顶面两色 13 固定器 14 绑带 15 钢边
function boardGeo() {
  const P = [], I = [], K = [], NA = 56, NT = 10, L = .78;
  const hw = a => { const x = Math.abs(a), w = .124 + .022 * Math.min(1, (x / .58) ** 2); return x < .58 ? w : w * Math.sqrt(Math.max(.02, 1 - ((x - .58) / (L - .58)) ** 2)); };
  const yb = a => { const x = Math.abs(a); return .02 + (x < .6 ? .006 * Math.max(0, 1 - (x / .6) ** 2) : 0) + (x > .56 ? ((x - .56) / .22) ** 2 * .075 : 0); };
  const v = (x, y, z, k) => { P.push(x, y, z); K.push(k); return P.length / 3 - 1; };
  const top = [], bot = [];
  for (let i = 0; i <= NA; i++) { const a = -L + 2 * L * i / NA, w = hw(a), y = yb(a); top.push([]); bot.push([]);
    for (let j = 0; j <= NT; j++) { const t = -w + 2 * w * j / NT;
      const stripe = ((a * 2.2 + t * 4 + 10) % 1) < .22, art = Math.abs(a) > .5 ? 12 : stripe ? 12 : 11;
      top[i].push(v(a, y + .013, t, art)); bot[i].push(v(a, y, t, 10)); } }
  for (let i = 0; i < NA; i++) for (let j = 0; j < NT; j++) { const a = top[i][j], b = top[i + 1][j], c = top[i][j + 1], d = top[i + 1][j + 1];
    I.push(a, c, b, b, c, d); const e = bot[i][j], f = bot[i + 1][j], g = bot[i][j + 1], h = bot[i + 1][j + 1]; I.push(e, f, g, f, h, g); }
  const rim = []; for (let i = 0; i <= NA; i++) rim.push(i === 0 || i === NA ? null : [i, 0]); // 侧边：沿周长一圈
  const ring = []; for (let i = 0; i <= NA; i++) ring.push([i, 0]); for (let j = 1; j <= NT; j++) ring.push([NA, j]); for (let i = NA - 1; i >= 0; i--) ring.push([i, NT]); for (let j = NT - 1; j >= 0; j--) ring.push([0, j]);
  for (let r = 0; r < ring.length; r++) { const [i, j] = ring[r], [i2, j2] = ring[(r + 1) % ring.length];
    const ta = P.slice(top[i][j] * 3, top[i][j] * 3 + 3), tb = P.slice(top[i2][j2] * 3, top[i2][j2] * 3 + 3), ba = P.slice(bot[i][j] * 3, bot[i][j] * 3 + 3), bb = P.slice(bot[i2][j2] * 3, bot[i2][j2] * 3 + 3);
    const A = v(...ta, 15), B2 = v(...tb, 15), C2 = v(...ba, 15), D2 = v(...bb, 15); I.push(A, C2, B2, B2, C2, D2); }
  const box = (c, X, Y, Z, k) => { for (const [n, u, w] of [[X, Y, Z], [mul(X, -1), Z, Y], [Y, Z, X], [mul(Y, -1), X, Z], [Z, X, Y], [mul(Z, -1), Y, X]]) {
      const o = add(c, n), q = [add(add(o, mul(u, -1)), mul(w, -1)), add(add(o, u), mul(w, -1)), add(add(o, u), w), add(add(o, mul(u, -1)), w)].map(p => v(p[0], p[1], p[2], k));
      I.push(q[0], q[1], q[2], q[0], q[2], q[3]); } };
  for (const [fa, ang] of [[.27, .26], [-.27, -.10]]) {
    const toe = [Math.sin(ang), 0, Math.cos(ang)], sd = [Math.cos(ang), 0, -Math.sin(ang)], Y = [0, 1, 0], y0 = yb(fa) + .013, at = (u, h, w) => add(add([fa, y0 + h, 0], mul(toe, u)), mul(sd, w));
    box(at(0, .012, 0), mul(sd, .095), mul(Y, .012), mul(toe, .15), 13);                                   // 底板
    for (const e of [1, -1]) box(at(-.02, .06, e * .088), mul(sd, .012), mul(Y, .05), mul(toe, .11), 13);   // 两侧的边框
    const lean = .28, hb = norm(add(mul(Y, Math.cos(lean)), mul(toe, -Math.sin(lean))));                         // 高背往前倾
    box(add(at(-.125, .02, 0), mul(hb, .06)), mul(sd, .08), mul(hb, .06), mul(cross(sd, hb), -.012), 13);    // 高背：下宽上窄、往前包住小腿，不是一块方板
    box(add(at(-.125, .02, 0), mul(hb, .165)), mul(sd, .058), mul(hb, .05), mul(cross(sd, hb), -.011), 13);
    box(at(.0, .125, 0), mul(sd, .09), mul(Y, .022), mul(toe, .035), 14);                                    // 脚踝绑带
    box(at(.105, .072, 0), mul(sd, .085), mul(Y, .016), mul(toe, .022), 14);                                  // 脚尖绑带
  }
  return { P: new Float32Array(P), I, K: new Uint8Array(K) };
}
const RD = self.RIDER, rig = (() => {
  if (!RD) return null;
  const b64 = s => { const t = atob(s), a = new Uint8Array(t.length); for (let i = 0; i < t.length; i++) a[i] = t.charCodeAt(i); return a.buffer; };
  const P0 = new Float32Array(b64(RD.pos)), I0 = new Uint16Array(b64(RD.idx)), K0 = new Uint8Array(b64(RD.col)), BI0 = new Uint8Array(b64(RD.bi)), BW0 = new Uint8Array(b64(RD.bw));
  const G = boardGeo(), n0 = P0.length / 3, nv = n0 + G.P.length / 3;
  const P = new Float32Array(nv * 3); P.set(P0); P.set(G.P, n0 * 3);
  const I = new Uint16Array(I0.length + G.I.length); I.set(I0); I.set(G.I.map(i => i + n0), I0.length);
  const K = new Uint8Array(nv); K.set(K0); K.set(G.K, n0);
  const BIx = new Uint8Array(nv * 4); BIx.set(BI0); for (let i = n0; i < nv; i++) BIx[i * 4] = 17;
  const BWx = new Uint8Array(nv * 4); BWx.set(BW0); for (let i = n0; i < nv; i++) BWx[i * 4] = 255;
  const N = new Float32Array(P.length);                                         // 静止姿势的法线
  for (let i = 0; i < I.length; i += 3) { const a = I[i] * 3, b = I[i + 1] * 3, c = I[i + 2] * 3;
    const u = [P[b] - P[a], P[b + 1] - P[a + 1], P[b + 2] - P[a + 2]], v = [P[c] - P[a], P[c + 1] - P[a + 1], P[c + 2] - P[a + 2]], n = cross(u, v);
    for (const k of [a, b, c]) { N[k] += n[0]; N[k + 1] += n[1]; N[k + 2] += n[2]; } }
  { const grp = new Map();                                                      // 颜色交界处复制出来的顶点：位置相同的法线合在一起，光照不出缝
    for (let i = 0; i < n0; i++) { const key = P[i * 3].toFixed(5) + ',' + P[i * 3 + 1].toFixed(5) + ',' + P[i * 3 + 2].toFixed(5); const g = grp.get(key); if (g) g.push(i); else grp.set(key, [i]); }
    for (const g of grp.values()) if (g.length > 1) { const sN = [0, 0, 0]; for (const i of g) for (let c = 0; c < 3; c++) sN[c] += N[i * 3 + c]; for (const i of g) for (let c = 0; c < 3; c++) N[i * 3 + c] = sN[c]; } }
  const Cv = new Float32Array(nv * 4);
  const vao = gl.createVertexArray(); gl.bindVertexArray(vao);
  const at = (loc, data, n, type, normd) => { buf(gl.ARRAY_BUFFER, data); gl.enableVertexAttribArray(loc); gl.vertexAttribPointer(loc, n, type, !!normd, 0, 0); };
  at(0, P, 3, gl.FLOAT); at(1, N, 3, gl.FLOAT); const cb = buf(gl.ARRAY_BUFFER, Cv, gl.DYNAMIC_DRAW); gl.enableVertexAttribArray(2); gl.vertexAttribPointer(2, 4, gl.FLOAT, false, 0, 0);
  buf(gl.ARRAY_BUFFER, BIx); gl.enableVertexAttribArray(3); gl.vertexAttribIPointer(3, 4, gl.UNSIGNED_BYTE, 0, 0);
  at(4, BWx, 4, gl.UNSIGNED_BYTE, true);
  buf(gl.ELEMENT_ARRAY_BUFFER, I); gl.bindVertexArray(null);
  return { vao, n: I.length, n0, K, Cv, cb, nv, J: RD.joints, M: new Float32Array(18 * 16), on: false, pal: null };
})();
// 衣服颜色：0 外套 1 外套深色 2 裤 3 手套 4 鞋 5 面罩 6 头盔 7 镜框 8 雪镜 9 绑带（第四位 = 光泽，≥2 是镜面）
function riderColors(pal) { if (!rig || rig.pal === pal) return; rig.pal = pal;
  for (let i = 0; i < rig.nv; i++) { rig.Cv.set(pal[rig.K[i]], i * 4); if (i < rig.n0 && (rig.K[i] === 0 || rig.K[i] === 2)) rig.Cv[i * 4 + 3] += 10; }
  gl.bindBuffer(gl.ARRAY_BUFFER, rig.cb); gl.bufferData(gl.ARRAY_BUFFER, rig.Cv, gl.DYNAMIC_DRAW); }
function riderDraw(pr) { if (!rig || !rig.on) return; if (pr.u.uJk) { gl.uniform4fv(pr.u.uJk, RPAL[0]); gl.uniform4fv(pr.u.uPt, RPAL[2]); if (pr.u.uJ2) { gl.uniform4fv(pr.u.uJ2, [...FIT.j2, .11]); gl.uniform4f(pr.u.uDs, FIT.d, FIT.y || .40, FIT.stripe || 0, 0); const sh = RD.joints['sh.L'], wr = RD.joints['wr.L'], al = Math.hypot(wr[0] - sh[0], wr[1] - sh[1]); gl.uniform4f(pr.u.uArm, sh[0], sh[1], (wr[0] - sh[0]) / al, (wr[1] - sh[1]) / al); } gl.uniform1f(pr.u.uHem, RD.hem || 0); } if (pr.u.uFl) gl.uniform1f(pr.u.uFl, clamp(vlen(R.v) / 18, 0, 1.4) + (R.air ? .5 : 0)); gl.uniformMatrix4fv(pr.u['uB[0]'] || pr.u.uB, false, rig.M); gl.bindVertexArray(rig.vao); gl.drawElements(gl.TRIANGLES, rig.n, gl.UNSIGNED_SHORT, 0); }
const BMAX = 12000, bodyV = new Float32Array(BMAX * 10), bodyI = new Uint16Array(BMAX * 6), body = { nv: 0, ni: 0 };
const bodyVao = gl.createVertexArray(); gl.bindVertexArray(bodyVao);
const bodyVB = buf(gl.ARRAY_BUFFER, bodyV, gl.DYNAMIC_DRAW);
gl.enableVertexAttribArray(0); gl.vertexAttribPointer(0, 3, gl.FLOAT, false, 40, 0); gl.enableVertexAttribArray(1); gl.vertexAttribPointer(1, 3, gl.FLOAT, false, 40, 12); gl.enableVertexAttribArray(2); gl.vertexAttribPointer(2, 4, gl.FLOAT, false, 40, 24);
const bodyIB = buf(gl.ELEMENT_ARRAY_BUFFER, bodyI, gl.DYNAMIC_DRAW); gl.bindVertexArray(null);
function bodyFlush() { if (!body.ni) return; gl.bindVertexArray(bodyVao); gl.bindBuffer(gl.ARRAY_BUFFER, bodyVB); gl.bufferSubData(gl.ARRAY_BUFFER, 0, bodyV.subarray(0, body.nv * 10));
  gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, bodyIB); gl.bufferSubData(gl.ELEMENT_ARRAY_BUFFER, 0, bodyI.subarray(0, body.ni)); body.dirty = false; }
function bodyDraw() { if (!body.ni) return; if (body.dirty) bodyFlush(); gl.bindVertexArray(bodyVao); gl.drawElements(gl.TRIANGLES, body.ni, gl.UNSIGNED_SHORT, 0); }
// 放样：沿一串关节点画一条平滑曲线，每一处按 prof(t) 给出椭圆截面（宽、厚），col(t) 给颜色
function loft(pts, prof, ref, col, sides = 14, seg = 7) {
  const P = [], m = pts.length, at = i => pts[clamp(i, 0, m - 1)];
  const ext = i => i < 0 ? sub(mul(pts[0], 2), pts[1]) : i >= m ? sub(mul(pts[m - 1], 2), pts[m - 2]) : pts[i];
  for (let i = 0; i < m - 1; i++) { const p0 = ext(i - 1), p1 = at(i), p2 = at(i + 1), p3 = ext(i + 2);
    for (let k = 0; k < seg; k++) { const t = k / seg, t2 = t * t, t3 = t2 * t;
      P.push([0, 1, 2].map(j => .5 * (2 * p1[j] + (-p0[j] + p2[j]) * t + (2 * p0[j] - 5 * p1[j] + 4 * p2[j] - p3[j]) * t2 + (-p0[j] + 3 * p1[j] - 3 * p2[j] + p3[j]) * t3))); } }
  P.push(pts[m - 1]);
  const L = [0]; for (let i = 1; i < P.length; i++) L.push(L[i - 1] + vlen(sub(P[i], P[i - 1]))); const tot = L[L.length - 1] || 1;
  const R0 = P.map((_, i) => prof(L[i] / tot));
  const v0 = body.nv; if (v0 + P.length * (sides + 1) >= BMAX) return;
  for (let i = 0; i < P.length; i++) {
    const T = norm(sub(P[Math.min(i + 1, P.length - 1)], P[Math.max(i - 1, 0)])), t = L[i] / tot, rf = typeof ref === 'function' ? ref(t) : ref;
    const Nn = norm(sub(rf, mul(T, dot(rf, T)))), Bn = cross(T, Nn), [ra, rb] = R0[i], c = col(t);
    const i0 = Math.max(i - 1, 0), i1 = Math.min(i + 1, P.length - 1), ds = (L[i1] - L[i0]) || 1, dr = ((R0[i1][0] + R0[i1][1]) - (R0[i0][0] + R0[i0][1])) * .5 / ds;
    for (let k = 0; k <= sides; k++) { const a = k / sides * 6.2832, ca = Math.cos(a), sa = Math.sin(a);
      const p = add(P[i], add(mul(Nn, ca * ra), mul(Bn, sa * rb))), en = norm(add(mul(Nn, ca / (ra || 1e-3)), mul(Bn, sa / (rb || 1e-3)))), nr = norm(sub(en, mul(T, clamp(dr, -3, 3))));
      const o = body.nv++ * 10; bodyV[o] = p[0]; bodyV[o + 1] = p[1]; bodyV[o + 2] = p[2]; bodyV[o + 3] = nr[0]; bodyV[o + 4] = nr[1]; bodyV[o + 5] = nr[2]; bodyV[o + 6] = c[0]; bodyV[o + 7] = c[1]; bodyV[o + 8] = c[2]; bodyV[o + 9] = c[3] || 0; } }
  for (let i = 0; i + 1 < P.length; i++) for (let k = 0; k < sides; k++) { const a = v0 + i * (sides + 1) + k, b = a + sides + 1; bodyI.set([a, b, a + 1, a + 1, b, b + 1], body.ni); body.ni += 6; }
  body.dirty = true;
}

// —— 雪痕 / 雪烟 / 飘雪 ——
// 板痕：中间压下去偏暗偏蓝，两边翻起的雪唇亮一点；粉雪里更深
const trailP = program(`layout(location=0) in vec3 aP; layout(location=1) in vec2 aT; layout(location=2) in vec3 aS; layout(location=3) in vec2 aE;
uniform mat4 uVP; out vec2 vT; out vec3 vS; out vec2 vE; out float vD; void main(){vT=aT;vS=aS;vE=aE;vD=distance(aP,uCam);gl_Position=uVP*vec4(aP,1.);}`,
  `in vec2 vT; in vec3 vS; in vec2 vE; in float vD; out vec4 o; void main(){
  // 横截面 x=-1..1：中间是板压下去的槽（立刃那一侧是陡壁），两边是被挤起来的雪唇。按截面坡度算法线，再跟平雪面比亮暗
  float x=vT.x, e=vE.x, sk=vE.y, pw=vT.y, ax=abs(x);
  float depth=(.6+.4*pw)*(1.-sk*.75), wall=x*e>0.?1.6:.75;
  float slope=ax<.7? -sign(x)*depth*1.6*wall*smoothstep(.15,.6,ax) : sign(x)*depth*.6*(ax<.84?1.:-1.)*smoothstep(1.,.86,ax);
  vec3 n=normalize(vec3(0.,1.,0.)-vS*slope);
  float sunI=dot(uSunCol,vec3(.3,.6,.1)), ambI=dot(uAmb,vec3(.3,.6,.1));
  float f0=clamp((uSun.y+.12)/1.12,0.,1.), f1=clamp((dot(n,uSun)+.12)/1.12,0.,1.);
  float groove=(1.-smoothstep(.45,.72,ax))*depth;
  float r=(f1*sunI*(1.-groove*.3)+ambI*(1.-groove*.45)*(.75+.25*n.y))/(f0*sunI+ambI+1e-4);
  vec3 c=vec3(clamp(r,.4,1.25))*mix(vec3(1.),vec3(.84,.91,1.04),groove*(1.-uNight*.5));   // 槽底天光少、偏冷
  c*=1.+.06*sk*(1.-ax)*(1.-uNight);                                      // 横搓过的雪被压实磨亮
  o=vec4(mix(vec3(1.),c,(1.-smoothstep(120.,260.,vD))*smoothstep(1.,.9,ax)),1.);}`);
// 雪烟：一团团会长大、会散开的细雪。太阳在前面时，它向前散射，自己发光
const pointP = program(`
layout(location=0) in vec4 aP; layout(location=1) in float aS;
uniform mat4 uVP; uniform float uPx; uniform sampler2D uShade; uniform vec4 uRect;
out float vA; out float vG; out float vSz; out float vSeed; out float vGrain;
void main(){gl_Position=uVP*vec4(aP.xyz,1.);vA=aP.w*smoothstep(1.5,6.,distance(aP.xyz,uCam)); vSeed=fract(aS*97.31); vGrain=step(aS,.2);   // 贴着镜头的雪雾淡掉，不把人糊住
  float sz=vGrain>.5?aS:aS*(.35+2.2*pow(1.-aP.w,.8));                  // 雪雾越老越大越淡；雪粒不长大
  gl_PointSize=clamp(uPx*sz/gl_Position.w,1.,72.); vSz=gl_PointSize;
  vec3 v=normalize(aP.xyz-uCam); float sh=texture(uShade,(aP.xz-uRect.xy)*uRect.zw).r;
  vG=(hg(dot(v,uSun),.72)*2.4+.22)*sh*(1.-uNight*.85);}`, `
in float vA; in float vG; in float vSz; in float vSeed; in float vGrain; out vec4 o;
void main(){vec2 c=gl_PointCoord-.5;float d=dot(c,c)*4.;
  if(vGrain>.5){float a=smoothstep(1.,.2,d)*vA*clamp(vSz/2.,.3,1.);       // 一粒粒冰晶：逆光时一闪一闪
    vec3 col=uSunCol*vG*2.6+uAmb; o=vec4(tm(col)*a,a); return;}
  float br=vnoise(c*5.+vSeed*37.)*.6+vnoise(c*11.+vSeed*11.)*.4;         // 边缘破碎，一团团的
  float a=exp(-d*2.6)*smoothstep(1.,.45,d)*smoothstep(.15,.65,br+.45-d*.45)*vA*vA*.30*clamp(vSz/4.,.35,1.);   // 圆的、边缘归零：叠多了也不会出方块
  vec3 col=uSunCol*min(vG,.9)+uAmb*1.15;
  o=vec4(tm(col)*a,a);}`);
const snowP = program(`
layout(location=0) in vec3 aP; uniform mat4 uVP; uniform float uPx; out float vG;
void main(){
  vec3 p=aP*60.+vec3(uTime*1.6+sin(uTime*.7+aP.y*30.)*.6,-uTime*(2.2+aP.x),uTime*.7);
  p=mod(p-uCam,60.)-30.+uCam;
  gl_Position=uVP*vec4(p,1.);gl_PointSize=clamp(uPx*.05/gl_Position.w,1.,7.);
  vG=.4+hg(dot(normalize(p-uCam),uSun),.7)*1.6;}`, `
in float vG; out vec4 o; void main(){float d=length(gl_PointCoord-.5);float a=smoothstep(.5,.15,d)*.8;o=vec4(tm(uSunCol*vG+uAmb*1.3)*a,a);}`);

// —— 云海：山脚下一层平铺的云。顶面起伏用噪声算，山从云里冒出来的地方按"云有多厚"淡掉 ——
const seaP = program(`
layout(location=0) in vec2 aP; uniform float uCY,uR; out vec3 vP;
uniform mat4 uVP;
void main(){vP=vec3(uCam.x+aP.x*uR,uCY,uCam.z+aP.y*uR);gl_Position=uVP*vec4(vP,1.);}`, `
in vec3 vP; out vec4 o; uniform sampler2D uHgt; uniform vec4 uHRect; uniform float uCY,uSea;
float top(vec2 w){return fbm(w)*.62+fbm(w*2.7+vec2(5.2,1.3))*.38;}
void main(){
  vec2 q=vP.xz; float d=length(vP-uCam), hd=length(q-uCam.xz);
  vec2 hu=(q-uHRect.xy)*uHRect.zw; float th=900.;
  if(hu.x>0.&&hu.x<1.&&hu.y>0.&&hu.y<1.) th=uCY-texture(uHgt,hu).r+10.;
  vec2 w=q*.00042+vec2(uTime*.0035,uTime*.0012);
  float n=top(w), e=.015;
  float cov=smoothstep(.30,.58,n+(uSea-1.)*.35);
  float a=cov*smoothstep(-20.,90.,th+n*90.-30.)*smoothstep(900.,2600.,hd)*clamp(uSea*1.5,0.,1.)*smoothstep(uCY+30.,uCY+140.,uCam.y);
  if(a<.004) discard;
  // 顶面法线：把噪声当成高度场，坡度越陡越像一团团的积云
  float nx=top(w+vec2(e,0.)), nz=top(w+vec2(0.,e));
  vec3 N=normalize(vec3((n-nx)*16.,1.,(n-nz)*16.));
  vec3 V=normalize(uCam-vP);
  float dif=clamp(dot(N,uSun)*.8+.3,0.,1.), crest=smoothstep(.36,.78,n);
  float fw=hg(dot(-V,uSun),.65);
  vec3 col=uSunCol*(dif*.75*(.35+.65*crest)+.06+fw*(.4+1.6*(1.-cov)))+uAmb*(.7+.6*N.y);
  col=mix(col,uAmb*vec3(.75,.95,1.4),(1.-crest)*.5);                  // 云的低洼处是冷蓝的
  a*=.55+.45*smoothstep(.3,.6,n);
  col=fog(col,vP);
  o=vec4(tm(col)*a,a);
}`);

// —— 樱花瓣：一直在风里飘，绕着镜头循环。小小的椭圆，会翻转，逆光时透粉光 ——
const petalP = program(`
layout(location=0) in vec3 aP; uniform mat4 uVP; uniform float uPx; out float vG; out float vRot; out float vFlip;
void main(){
  float ph=aP.x*40.+aP.z*23.;
  vec3 p=aP.zxy*44.+vec3(uTime*2.0+sin(uTime*.9+ph)*1.2,-uTime*(1.1+.7*aP.y)+sin(uTime*1.7+ph)*.4,uTime*.9+cos(uTime*.8+ph)*1.0);
  p=mod(p-uCam,44.)-22.+uCam;
  gl_Position=uVP*vec4(p,1.);gl_PointSize=clamp(uPx*.2/gl_Position.w,2.,36.);
  vRot=uTime*(1.+aP.y*2.)+ph; vFlip=abs(sin(uTime*(1.5+aP.x*2.)+ph));
  vG=hg(dot(normalize(p-uCam),uSun),.6);}`, `
in float vG; in float vRot; in float vFlip; out vec4 o;
void main(){vec2 c=gl_PointCoord-.5; float cs=cos(vRot),sn=sin(vRot); c=mat2(cs,sn,-sn,cs)*c; c.x/=max(vFlip,.25)*.55; c.y/=.95;
  float d=length(c)*2.; float a=smoothstep(1.,.75,d)*.9;
  vec3 col=mix(vec3(.95,.42,.58),vec3(1.,.72,.8),vFlip)*(uSunCol*(.30+vG*1.1)+uAmb*.8+vec3(.35,.12,.2)*(1.-uNight*.92));   // 夜里花瓣不自己发光，只被月光和灯照到
  a*=1.-.55*uNight; o=vec4(tm(col)*a,a);}`);

// ───────────────────────── 网格 ─────────────────────────
function buf(target, data, usage) { const b = gl.createBuffer(); gl.bindBuffer(target, b); gl.bufferData(target, data, usage || gl.STATIC_DRAW); return b; }
function gridMesh(g, drop, chunk) {
  const nx = g.nx, nz = g.nz, P = new Float32Array(nx * nz * 3), N = new Int8Array(nx * nz * 4), h = g.h;
  for (let j = 0; j < nz; j++) for (let i = 0; i < nx; i++) {
    const o = j * nx + i; P[o * 3] = g.x0 + i * g.cell; P[o * 3 + 1] = h[o] - drop; P[o * 3 + 2] = g.z0 + j * g.cell;
    const hl = h[o - (i > 0 ? 1 : 0)], hr = h[o + (i < nx - 1 ? 1 : 0)], hu = h[o - (j > 0 ? nx : 0)], hd = h[o + (j < nz - 1 ? nx : 0)];
    const n = norm([hl - hr, 2 * g.cell, hu - hd]); N[o * 4] = n[0] * 127; N[o * 4 + 1] = n[1] * 127; N[o * 4 + 2] = n[2] * 127;
  }
  const I = new Uint32Array((nx - 1) * (nz - 1) * 6), chunks = []; let k = 0;
  for (let cj = 0; cj < nz - 1; cj += chunk) for (let ci = 0; ci < nx - 1; ci += chunk) {
    const start = k, i1 = Math.min(nx - 1, ci + chunk), j1 = Math.min(nz - 1, cj + chunk); let lo = 1e9, hi = -1e9;
    for (let j = cj; j < j1; j++) for (let i = ci; i < i1; i++) { const a = j * nx + i; I[k++] = a; I[k++] = a + nx; I[k++] = a + 1; I[k++] = a + 1; I[k++] = a + nx; I[k++] = a + nx + 1; const y = h[a]; if (y < lo) lo = y; if (y > hi) hi = y; }
    const sx = (i1 - ci) * g.cell, sz = (j1 - cj) * g.cell;
    chunks.push({ start, count: k - start, x: g.x0 + ci * g.cell + sx / 2, y: (lo + hi) / 2 - drop, z: g.z0 + cj * g.cell + sz / 2, rad: Math.hypot(sx, sz, hi - lo) / 2 + 20 });
  }
  const vao = gl.createVertexArray(); gl.bindVertexArray(vao);
  buf(gl.ARRAY_BUFFER, P); gl.enableVertexAttribArray(0); gl.vertexAttribPointer(0, 3, gl.FLOAT, false, 0, 0);
  buf(gl.ARRAY_BUFFER, N); gl.enableVertexAttribArray(1); gl.vertexAttribPointer(1, 3, gl.BYTE, true, 4, 0);
  buf(gl.ELEMENT_ARRAY_BUFFER, I); gl.bindVertexArray(null);
  return { vao, chunks };
}
const detMesh = gridMesh(DET, 0, 60), farMesh = gridMesh(FAR, FAR_DROP, 64);

// 树的形状：云杉 = 四层挂雪的圆锥；白桦 = 一根白干加几根枝
function tube(out, a, b, r0, r1, sides, k) {
  const y = norm(sub(b, a)), x = norm(cross(y, Math.abs(y[1]) > .9 ? [1, 0, 0] : [0, 1, 0])), z = cross(x, y);
  for (let i = 0; i < sides; i++) {
    const a0 = i / sides * 6.2832, a1 = (i + 1) / sides * 6.2832;
    const d0 = add(mul(x, Math.cos(a0)), mul(z, Math.sin(a0))), d1 = add(mul(x, Math.cos(a1)), mul(z, Math.sin(a1)));
    const p00 = add(a, mul(d0, r0)), p01 = add(a, mul(d1, r0)), p10 = add(b, mul(d0, r1)), p11 = add(b, mul(d1, r1));
    out.push(...p00, ...d0, k, ...p01, ...d1, k, ...p10, ...d0, k, ...p01, ...d1, k, ...p11, ...d1, k, ...p10, ...d0, k);
  }
}
function cone(out, r, y0, y1, sides, rot) {
  for (let i = 0; i < sides; i++) {
    const a0 = i / sides * 6.2832 + rot, a1 = (i + 1) / sides * 6.2832 + rot, hgt = y1 - y0;
    const n0 = norm([Math.cos(a0) * hgt, r, Math.sin(a0) * hgt]), n1 = norm([Math.cos(a1) * hgt, r, Math.sin(a1) * hgt]), nm = norm(add(n0, n1));
    out.push(Math.cos(a0) * r, y0, Math.sin(a0) * r, ...n0, 1, Math.cos(a1) * r, y0, Math.sin(a1) * r, ...n1, 1, 0, y1, 0, ...nm, 2);
  }
}
function treeMesh(verts) {
  const vao = gl.createVertexArray(); gl.bindVertexArray(vao); buf(gl.ARRAY_BUFFER, new Float32Array(verts));
  gl.enableVertexAttribArray(0); gl.vertexAttribPointer(0, 3, gl.FLOAT, false, 28, 0);
  gl.enableVertexAttribArray(1); gl.vertexAttribPointer(1, 3, gl.FLOAT, false, 28, 12);
  gl.enableVertexAttribArray(2); gl.vertexAttribPointer(2, 1, gl.FLOAT, false, 28, 24);
  gl.enableVertexAttribArray(3); gl.vertexAttribDivisor(3, 1); gl.enableVertexAttribArray(4); gl.vertexAttribDivisor(4, 1);
  gl.bindVertexArray(null); return { vao, n: verts.length / 7 };
}
// 北海道挂雪的冷杉（椴松）：不是一层层的圆盘，是一根根向外伸、被雪压得往下垂的枝。
// 每根枝上面驮着一条鼓鼓囊囊、高低不平的雪垫（种类 1→2，边上露针叶），下面是垂着的暗绿针叶（种类 5）。
// 枝的长短、朝向、下垂、积雪多少每根都不一样，树冠轮廓就是不规则的一团团。做三种不同的树，实例随机分配。
function firGrid(out, G, up) {                       // G[i][j] = {p, k}：按网格出三角形，法线由相邻面平均
  const ni = G.length, nj = G[0].length, N = G.map(r => r.map(() => [0, 0, 0]));
  const face = (a, b, c) => { let n = cross(sub(b.p, a.p), sub(c.p, a.p)); if ((n[1] < 0) === up) n = mul(n, -1); return n; };
  const quads = [];
  for (let i = 0; i + 1 < ni; i++) for (let j = 0; j + 1 < nj; j++) {
    const a = [i, j], b = [i + 1, j], c = [i + 1, j + 1], d = [i, j + 1];
    for (const t of [[a, b, c], [a, c, d]]) { const P = t.map(([x, y]) => G[x][y]); if (P[0].p === P[1].p || P[1].p === P[2].p || P[0].p === P[2].p) continue;
      const n = face(...P); if (Math.hypot(...n) < 1e-9) continue; t.forEach(([x, y]) => { N[x][y] = add(N[x][y], n); }); quads.push(t); } }
  for (const t of quads) for (const [x, y] of t) { const g = G[x][y], m = N[x][y], l = Math.hypot(...m) || 1, n = [m[0] / l, m[1] / l, m[2] / l]; out.push(...g.p, ...n, g.k); }
}
function fir(out, seed, lvl) {                       // lvl 0 近处细模型，1 中，2 远
  const R = (a, b) => hash2(seed * 131 + a * 7 + 3, b * 17 + seed * 29 + 1);
  tube(out, [0, 0, 0], [0, .5, 0], .026, .012, lvl ? 4 : 6, 0);
  const W = [8, 6, 3][lvl], NL = [2, 1, 1][lvl], CJ = lvl === 2 ? [-1, 1] : lvl ? [-1, 0, 1] : [-1, -.6, 0, .6, 1];
  const bend = [(R(1, 1) - .5) * .05, (R(2, 1) - .5) * .05];   // 树梢歪向一边
  {                                                   // 树心：一根暗绿的针叶锥，枝与枝之间看进去是深绿，不透天
    const S = [9, 6, 5][lvl], H = [[.1, .085], [.35, .07], [.62, .048], [.8, .028], [.93, .0]];
    const G = H.map(([y, r]) => { const row = []; for (let i = 0; i <= S; i++) { const a = i / S * 6.2832, k = r * (.8 + .4 * R(i % S, y * 50 | 0));
      row.push({ p: [Math.cos(a) * k + bend[0] * y * y, y, Math.sin(a) * k + bend[1] * y * y], k: y > .7 ? 1.9 : 1 }); } return row; });   // 树梢被雪糊住
    firGrid(out, G, true);
  }
  for (let w = 0; w < W; w++) {
    const f = w / (W - 1), y = .12 + .80 * Math.pow(f, .78) + (w && w < W - 1 ? (R(w, 2) - .5) * .5 / W : 0);
    const rmax = (.21 * Math.pow(1 - f, .8) + .045) * (.8 + .4 * R(w, 3));
    const nb = Math.max(3, Math.round([6.5, 4.6, 4.4][lvl] - [3.2, 2, 1][lvl] * f + R(w, 4) * .9)), rot = R(w, 5) * 6.283;
    const cx = bend[0] * f * f, cz = bend[1] * f * f;
    for (let b = 0; b < nb; b++) {
      const h = w * 13 + b, a = rot + (b + (R(h, 6) - .5) * .7) / nb * 6.283;
      let L = rmax * (.6 + .55 * R(h, 7)); if (R(h, 8) < .12) L *= .55;          // 偶尔一根短枝（断过、被压折过）
      const droop = L * (.22 + .4 * R(h, 9)) * (1 - .45 * f), wd = L * (.62 + .3 * R(h, 10)), snowK = .75 + .5 * R(h, 11), topK = 1.6 + .4 * R(h, 12);
      const d = [Math.cos(a), 0, Math.sin(a)], sd = [-Math.sin(a), 0, Math.cos(a)];
      const top = [], bot = [];
      for (let i = lvl === 2 ? 1 : 0; i <= NL; i++) {
        const t = .06 + .94 * i / NL, r = t * L, py = y + .04 * r - droop * t * t, hw = wd * (.3 + .7 * t) * (1 - .4 * t * t * t) * (.8 + .4 * R(h + i * 3, 50));
        const C = [cx + d[0] * r, py, cz + d[2] * r], thick = hw * (.45 + .4 * R(h + i * 5, 13)) * snowK;
        const rowT = [], rowB = [];
        for (const x of CJ) {
          const e = Math.abs(x) > .99, j = (R(h + i * 5, 20 + x * 4) - .5);
          const dr = hw * (.28 + .16 * R(h + i, 30 + Math.sign(x))), lift = thick * Math.pow(Math.max(0, Math.cos(x * 1.5708)), .7) * (1 + (e ? 0 : .5 * j)) - dr * Math.pow(Math.abs(x), 3);   // 雪垫中间鼓、两边垂，高低不齐
          const p = add(add(C, mul(sd, x * hw * (1 + (e ? .15 * j : 0)))), [0, lift, 0]);
          rowT.push({ p, k: e ? 1 : 1 + (topK - 1) * Math.pow(1 - Math.abs(x), .6) });
        }
        for (let q = 0; q < 3; q++) {                                             // 底面：两边接着雪垫的边，中间垂下一团针叶
          const x = q - 1; if (x) { rowB.push({ p: rowT[x < 0 ? 0 : rowT.length - 1].p, k: 5 }); continue; }
          rowB.push({ p: add(C, [0, -hw * (.12 + .12 * R(h + i, 40)), 0]), k: 5 }); }
        top.push(rowT); bot.push(rowB);
      }
      const tipR = L * 1.1, tipY = y + .04 * tipR - droop * 1.18 - wd * .12;          // 枝梢：收成一个往下勾的尖
      const tip = { p: [cx + d[0] * tipR, tipY, cz + d[2] * tipR], k: 1 }, root = { p: [cx * .5, y + wd * .15, cz * .5], k: topK };
      top.push(top[0].map(() => tip)); const tipB = { p: tip.p, k: 5 }; bot.push(bot[0].map(() => tipB));
      const rootB = { p: [cx * .5, y - wd * .2, cz * .5], k: 5 }; top.unshift(top[0].map(() => root)); bot.unshift(bot[0].map(() => rootB));
      firGrid(out, top, true); if (lvl < 2) firGrid(out, bot, false);
    }
  }
  // 树梢：一团歪着的雪帽，不是一根尖刺
  if (lvl > 0) return;
  const cap = [bend[0] * 1.05, .93, bend[1] * 1.05], A = lvl ? 5 : 7, B = lvl ? 2 : 3, P = [];
  for (let j = 0; j <= B; j++) for (let i = 0; i < A; i++) { const t = j / B * Math.PI, ph = i / A * 6.2832, n = [Math.sin(t) * Math.cos(ph), Math.cos(t), Math.sin(t) * Math.sin(ph)], k = 1 + (R(i, j + 60) - .5) * .4;
    P.push({ p: [cap[0] + n[0] * .02 * k * (n[1] > 0 ? 1 - n[1] * .6 : 1), cap[1] + n[1] * .055 * k + (j === 0 ? .03 : 0), cap[2] + n[2] * .02 * k], k: n[1] > -.4 ? 1.9 : 1 }); }
  const G = []; for (let j = 0; j <= B; j++) { const r = []; for (let i = 0; i <= A; i++) r.push(P[j * A + i % A]); G.push(r); }
  firGrid(out, G, true);
}
const FIRV = 3, conV = [[], [], []], conLoV = [[], [], []], conFarV = [[], [], []], birV = [];
for (let v = 0; v < FIRV; v++) { fir(conV[v], v + 1, 0); fir(conLoV[v], v + 1, 1); fir(conFarV[v], v + 1, 2); }   // 三种树 × 三档细节
tube(birV, [0, 0, 0], [0, 1, 0], .017, .004, 5, 3);
for (let b = 0; b < 7; b++) {
  const y = .36 + b * .085, a = b * 2.4, L = .30 - b * .022, e = [Math.cos(a) * L, y + L * .75, Math.sin(a) * L];
  tube(birV, [0, y, 0], e, .007, .002, 3, 4);
  const m = [e[0] * .55, y + L * .42, e[2] * .55]; tube(birV, m, [m[0] + Math.cos(a + 1.3) * L * .5, m[1] + L * .45, m[2] + Math.sin(a + 1.3) * L * .5], .004, .0015, 3, 4);
}
// 冬樱：弯的深色树干，几根斜伸的枝，枝头一团团粉色花云（种类 6）
const sakV = [];
{ const lump = (c, r, sy) => { const A = 6, B = 3, P = [];
    for (let j = 0; j <= B; j++) for (let i = 0; i < A; i++) { const t = j / B * Math.PI, p = i / A * 6.2832 + j * .4, n = [Math.sin(t) * Math.cos(p), Math.cos(t), Math.sin(t) * Math.sin(p)];
      const k = 1 + (hash2(i + c[0] * 99 | 0, j + c[2] * 77 | 0) - .5) * .35; P.push({ p: [c[0] + n[0] * r * k, c[1] + n[1] * r * sy * k, c[2] + n[2] * r * k], n }); }
    const V = (j, i) => P[j * A + (i % A)];
    for (let j = 0; j < B; j++) for (let i = 0; i < A; i++) { const a = V(j, i), b = V(j + 1, i), c2 = V(j, i + 1), d = V(j + 1, i + 1);
      for (const q of [a, b, c2, c2, b, d]) sakV.push(...q.p, ...q.n, 6); } };
  tube(sakV, [0, 0, 0], [.04, .22, .02], .035, .028, 6, 0); tube(sakV, [.04, .22, .02], [-.01, .40, 0], .028, .022, 6, 0);
  for (let k = 0; k < 4; k++) { const a = k * 1.7; lump([Math.cos(a) * .09, .68 + .06 * (k & 1), Math.sin(a) * .09], .15, .8); }
  for (let b = 0; b < 6; b++) {
    const a = b * 1.05 + .3, L = .34 + .1 * hash2(b, 3), y0 = .30 + b * .025, e = [Math.cos(a) * L, y0 + .24 + .08 * hash2(b, 9), Math.sin(a) * L];
    tube(sakV, [0, y0, 0], e, .018, .008, 4, 0);
    for (let k = 0; k < 3; k++) { const t = .55 + k * .22, w = (hash2(b, k + 30) - .5) * .12;   // 枝上一串花团，大小不一
      lump([e[0] * t - Math.sin(a) * w, e[1] * (.8 + .2 * t) + .06 + .04 * hash2(k, b), e[2] * t + Math.cos(a) * w], .10 + .05 * hash2(b, k + 7), .85); }
  } }

const conMesh = conV.map(treeMesh), conLo = conLoV.map(treeMesh), conFar = conFarV.map(treeMesh), birMesh = treeMesh(birV), sakMesh = treeMesh(sakV);
for (const c of treeChunks) {
  const vs = [[], [], []]; for (let i = 0; i < c.con.length; i += 5) { const v = Math.floor((c.con[i + 4] * 3.183 % 1) * FIRV); for (let q = 0; q < 5; q++) vs[v].push(c.con[i + q]); }
  c.bcv = vs.map(a => a.length ? buf(gl.ARRAY_BUFFER, new Float32Array(a)) : null); c.ncv = vs.map(a => a.length / 5);
  c.bc = c.con.length ? 1 : null; c.bb = c.bir.length ? buf(gl.ARRAY_BUFFER, c.bir) : null; c.nc = c.con.length / 5; c.nb = c.bir.length / 5;
  c.bs = c.sak.length ? buf(gl.ARRAY_BUFFER, c.sak) : null; c.ns = c.sak.length / 5; c.con = c.bir = c.sak = null; }

// 盒子、椭球
function shapeMesh(P, N, I) {
  const vao = gl.createVertexArray(); gl.bindVertexArray(vao);
  buf(gl.ARRAY_BUFFER, new Float32Array(P)); gl.enableVertexAttribArray(0); gl.vertexAttribPointer(0, 3, gl.FLOAT, false, 0, 0);
  buf(gl.ARRAY_BUFFER, new Float32Array(N)); gl.enableVertexAttribArray(1); gl.vertexAttribPointer(1, 3, gl.FLOAT, false, 0, 0);
  buf(gl.ELEMENT_ARRAY_BUFFER, new Uint16Array(I));
  const MAXI = 4096, data = new Float32Array(MAXI * 20), ib = buf(gl.ARRAY_BUFFER, data, gl.DYNAMIC_DRAW);
  for (let k = 0; k < 5; k++) { gl.enableVertexAttribArray(3 + k); gl.vertexAttribPointer(3 + k, 4, gl.FLOAT, false, 80, k * 16); gl.vertexAttribDivisor(3 + k, 1); }
  gl.bindVertexArray(null); return { vao, ib, data, n: 0, count: I.length, MAXI };
}
const boxes = (() => { const P = [], N = [], I = [];
  for (let a = 0; a < 3; a++) for (const s of [-1, 1]) { const b = (a + 1) % 3, c = (a + 2) % 3, o = P.length / 3;
    for (const [u, v] of [[-1, -1], [1, -1], [1, 1], [-1, 1]]) { const p = [0, 0, 0]; p[a] = s * .5; p[b] = u * .5; p[c] = v * .5; P.push(...p); const n = [0, 0, 0]; n[a] = s; N.push(...n); }
    I.push(o, o + 1, o + 2, o, o + 2, o + 3); }
  return shapeMesh(P, N, I); })();
const balls = (() => { const P = [], N = [], I = [], A = 12, B = 8;
  for (let j = 0; j <= B; j++) for (let i = 0; i <= A; i++) { const t = j / B * Math.PI, p = i / A * 6.2832, n = [Math.sin(t) * Math.cos(p), Math.cos(t), Math.sin(t) * Math.sin(p)]; P.push(n[0] * .5, n[1] * .5, n[2] * .5); N.push(...n); }
  for (let j = 0; j < B; j++) for (let i = 0; i < A; i++) { const a = j * (A + 1) + i; I.push(a, a + A + 1, a + 1, a + 1, a + A + 1, a + A + 2); }
  return shapeMesh(P, N, I); })();
// 在 a、b 两点之间放一根"肢体"：人的四肢、雪板、缆绳、塔架都是它
function limb(batch, a, b, wx, wz, ref, col, gloss) {
  if (batch.n >= batch.MAXI) return;
  const Y = sub(b, a), L = vlen(Y) || 1e-4, y = mul(Y, 1 / L); let x = cross(y, ref); if (vlen(x) < 1e-3) x = cross(y, [1, 0, 0]); x = norm(x); const z = cross(x, y);
  const d = batch.data, o = batch.n++ * 20;
  d[o] = x[0] * wx; d[o + 1] = x[1] * wx; d[o + 2] = x[2] * wx; d[o + 3] = 0;
  d[o + 4] = Y[0]; d[o + 5] = Y[1]; d[o + 6] = Y[2]; d[o + 7] = 0;
  d[o + 8] = z[0] * wz; d[o + 9] = z[1] * wz; d[o + 10] = z[2] * wz; d[o + 11] = 0;
  d[o + 12] = (a[0] + b[0]) / 2; d[o + 13] = (a[1] + b[1]) / 2; d[o + 14] = (a[2] + b[2]) / 2; d[o + 15] = 1;
  d[o + 16] = col[0]; d[o + 17] = col[1]; d[o + 18] = col[2]; d[o + 19] = gloss || 0;
}
function drawShapes(batch) {
  if (!batch.n) return; gl.bindVertexArray(batch.vao); gl.bindBuffer(gl.ARRAY_BUFFER, batch.ib);
  gl.bufferSubData(gl.ARRAY_BUFFER, 0, batch.data.subarray(0, batch.n * 20)); gl.drawElementsInstanced(gl.TRIANGLES, batch.count, gl.UNSIGNED_SHORT, 0, batch.n);
}

// 贴图只有三张，全是算出来的：雪道/森林规则图、山体阴影图、近处的树影深度图
function tex(unit, w, h, ifmt, fmt, type, data, filter) {
  const t = gl.createTexture(); gl.activeTexture(gl.TEXTURE0 + unit); gl.bindTexture(gl.TEXTURE_2D, t);
  gl.pixelStorei(gl.UNPACK_ALIGNMENT, 1); gl.texImage2D(gl.TEXTURE_2D, 0, ifmt, w, h, 0, fmt, type, data);
  gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, filter); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, filter);
  gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE); return t;
}
tex(0, NX, NZ, gl.RG8, gl.RG, gl.UNSIGNED_BYTE, mask, gl.LINEAR);
const SNX = (NX + 1) >> 1, SNZ = (NZ + 1) >> 1, shadeData = new Uint8Array(SNX * SNZ);
const shadeTex = tex(1, SNX, SNZ, gl.R8, gl.RED, gl.UNSIGNED_BYTE, shadeData, gl.LINEAR);
const SHN = 2048, shTex = tex(2, SHN, SHN, gl.DEPTH_COMPONENT24, gl.DEPTH_COMPONENT, gl.UNSIGNED_INT, null, gl.LINEAR);
gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_COMPARE_MODE, gl.COMPARE_REF_TO_TEXTURE); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_COMPARE_FUNC, gl.LEQUAL);
const shFbo = gl.createFramebuffer(); gl.bindFramebuffer(gl.FRAMEBUFFER, shFbo);
gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.TEXTURE_2D, shTex, 0); gl.drawBuffers([gl.NONE]); gl.readBuffer(gl.NONE); gl.bindFramebuffer(gl.FRAMEBUFFER, null);
const RECT = [DET.x0 - CELL / 2, DET.z0 - CELL / 2, 1 / (NX * CELL), 1 / (NZ * CELL)];
tex(3, FAR.nx, FAR.nz, gl.R16F, gl.RED, gl.FLOAT, FAR.h, gl.LINEAR);   // 远景高度：云海用它判断哪里云厚、哪里山冒头
const HRECT = [FAR.x0 - FAR.cell / 2, FAR.z0 - FAR.cell / 2, 1 / (FAR.nx * FAR.cell), 1 / (FAR.nz * FAR.cell)];

const skyVao = gl.createVertexArray(); gl.bindVertexArray(skyVao); buf(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3])); gl.enableVertexAttribArray(0); gl.vertexAttribPointer(0, 2, gl.FLOAT, false, 0, 0);
const TRAIL_MAX = 6000, TRS = 10, trailData = new Float32Array(TRAIL_MAX * 6 * TRS), trailVao = gl.createVertexArray(); gl.bindVertexArray(trailVao);   // 板痕留着，换雪道也不清
const trailBuf = buf(gl.ARRAY_BUFFER, trailData, gl.DYNAMIC_DRAW); gl.enableVertexAttribArray(0); gl.vertexAttribPointer(0, 3, gl.FLOAT, false, TRS * 4, 0);
gl.enableVertexAttribArray(1); gl.vertexAttribPointer(1, 2, gl.FLOAT, false, TRS * 4, 12);
gl.enableVertexAttribArray(2); gl.vertexAttribPointer(2, 3, gl.FLOAT, false, TRS * 4, 20); gl.enableVertexAttribArray(3); gl.vertexAttribPointer(3, 2, gl.FLOAT, false, TRS * 4, 32);
const PMAX = 3000, partData = new Float32Array(PMAX * 5), partVao = gl.createVertexArray(); gl.bindVertexArray(partVao);
const partBuf = buf(gl.ARRAY_BUFFER, partData, gl.DYNAMIC_DRAW); gl.enableVertexAttribArray(0); gl.vertexAttribPointer(0, 4, gl.FLOAT, false, 20, 0);
gl.enableVertexAttribArray(1); gl.vertexAttribPointer(1, 1, gl.FLOAT, false, 20, 16);
const SNOWN = 6000, snowVao = gl.createVertexArray(); gl.bindVertexArray(snowVao);
{ const a = new Float32Array(SNOWN * 3); for (let i = 0; i < a.length; i++) a[i] = hash2(i, 77); buf(gl.ARRAY_BUFFER, a); gl.enableVertexAttribArray(0); gl.vertexAttribPointer(0, 3, gl.FLOAT, false, 0, 0); }
gl.bindVertexArray(null);

// ───────────────────────── 后期：泛光、光束、调色 ─────────────────────────
// 先把整个画面记成"光有多亮"的浮点图，再像冲洗胶片一样：亮处溢出泛光、太阳穿过树缝拉出光束、暗部偏蓝亮部偏暖
const POST_VS = `layout(location=0) in vec2 aP; out vec2 vUv; void main(){vUv=aP*.5+.5;gl_Position=vec4(aP,0.,1.);}`;
const postPre = program(POST_VS, `in vec2 vUv; out vec4 o; uniform sampler2D uSrc; uniform vec2 uTx; uniform float uThr;
void main(){vec3 c=vec3(0.);
  for(int i=0;i<4;i++){vec2 d=vec2(i&1,i>>1)*2.-1.;vec3 s=texture(uSrc,vUv+uTx*d).rgb;c+=s/(1.+max(max(s.r,s.g),s.b)*.05);}  // 压一压孤立的亮点，免得闪
  c*=.25; float l=max(max(c.r,c.g),c.b), kn=uThr*.5, sf=clamp(l-uThr+kn,0.,2.*kn); sf=sf*sf/(4.*kn+1e-4);
  o=vec4(c*max(sf,l-uThr)/max(l,1e-4),1.);}`);
const postDown = program(POST_VS, `in vec2 vUv; out vec4 o; uniform sampler2D uSrc; uniform vec2 uTx;
void main(){vec3 c=texture(uSrc,vUv).rgb*4.;c+=texture(uSrc,vUv+uTx*vec2(-1,-1)).rgb+texture(uSrc,vUv+uTx*vec2(1,-1)).rgb+texture(uSrc,vUv+uTx*vec2(-1,1)).rgb+texture(uSrc,vUv+uTx*vec2(1,1)).rgb;o=vec4(c/8.,1.);}`);
const postUp = program(POST_VS, `in vec2 vUv; out vec4 o; uniform sampler2D uSrc; uniform vec2 uTx; uniform float uK;
void main(){vec3 c=texture(uSrc,vUv).rgb*4.;
  c+=(texture(uSrc,vUv+uTx*vec2(-1,0)).rgb+texture(uSrc,vUv+uTx*vec2(1,0)).rgb+texture(uSrc,vUv+uTx*vec2(0,-1)).rgb+texture(uSrc,vUv+uTx*vec2(0,1)).rgb)*2.;
  c+=texture(uSrc,vUv+uTx*vec2(-1,-1)).rgb+texture(uSrc,vUv+uTx*vec2(1,-1)).rgb+texture(uSrc,vUv+uTx*vec2(-1,1)).rgb+texture(uSrc,vUv+uTx*vec2(1,1)).rgb;
  o=vec4(c/16.*uK,1.);}`);
// 光束：只取"太阳附近、没被挡住的天"，再朝太阳方向径向拖尾
const postMask = program(POST_VS, `in vec2 vUv; out vec4 o; uniform sampler2D uSrc; uniform vec2 uSunUv; uniform float uAsp;
void main(){vec4 s=texture(uSrc,vUv);vec2 d=(vUv-uSunUv)*vec2(uAsp,1.);float w=exp(-dot(d,d)*22.);
  vec3 c=max(min(s.rgb,vec3(8.))-1.2,0.);                              // 只要比天空底色亮的那部分
  o=vec4(c*(1.-s.a)*w,1.);}`);
const postRays = program(POST_VS, `in vec2 vUv; out vec4 o; uniform sampler2D uSrc; uniform vec2 uSunUv; uniform float uLen;
void main(){vec2 dl=(vUv-uSunUv)*uLen/48.; vec2 uv=vUv-dl*hash12(gl_FragCoord.xy); vec3 a=vec3(0.); float w=1.;
  for(int i=0;i<48;i++){a+=texture(uSrc,uv).rgb*w;w*=.955;uv-=dl;}
  o=vec4(a/22.,1.);}`);
const postFinal = program(POST_VS, `in vec2 vUv; out vec4 o; uniform sampler2D uSrc,uBloom,uRays,uDepth; uniform float uBloomK,uRaysK,uGrade,uDof,uFocus,uFilt; uniform vec2 uPxl;
float lin(vec2 uv){float z=texture(uDepth,uv).r*2.-1.;return 2.*.4*70000./(70000.4-z*69999.6);}
float coc(float d){return clamp(abs(d-uFocus)/d*uDof,0.,18.);}
void main(){
  vec3 c=texture(uSrc,vUv).rgb;
  if(uDof>0.){                                                         // 拍照模式的景深：离对焦距离越远越虚
    float r0=coc(lin(vUv)); vec3 acc=c; float wsum=1.;
    for(int i=0;i<24;i++){float fi=float(i)+.5; float an=fi*2.39996; vec2 off=vec2(cos(an),sin(an))*sqrt(fi/24.)*18.;
      vec2 uv=vUv+off*uPxl; float r=coc(lin(uv)); float w=smoothstep(length(off)-1.,length(off)+1.,max(r,min(r0,r)));
      acc+=texture(uSrc,uv).rgb*w; wsum+=w;}
    c=acc/wsum;}
  c+=texture(uBloom,vUv).rgb*uBloomK+texture(uRays,vUv).rgb*uRaysK*.55;
  c=(c*(2.51*c+.03))/(c*(2.43*c+.59)+.14); c=clamp(c,0.,1.);
  float l=dot(c,vec3(.2126,.7152,.0722));
  c*=mix(vec3(1.),vec3(.91,.98,1.04),(1.-smoothstep(.04,.6,l))*uGrade);     // 暗部推向深蓝
  c*=mix(vec3(1.),vec3(1.07,1.01,.89),smoothstep(.5,1.,l)*uGrade);           // 亮部一点暖
  c=max(mix(vec3(l),c,1.18),0.);                                         // 颜色更浓：像画，不像照片
  c=mix(c,c*c*(3.-2.*c),.32);                                              // 轻轻的 S 曲线，把对比拉开
  c=pow(c,vec3(1./2.2));
  // 拍照滤镜：1 胶片 2 黑白 3 冷调 4 版画
  if(uFilt>.5&&uFilt<1.5){float m=dot(c,vec3(.3,.59,.11));c=mix(vec3(m),c,.8)*vec3(1.06,1.,.9)*.92+vec3(.05,.04,.05);c+=(hash12(gl_FragCoord.xy*1.3+fract(uTime)*50.)-.5)*.05;}
  else if(uFilt<2.5&&uFilt>1.5){float m=dot(c,vec3(.3,.59,.11));m=smoothstep(.02,.98,m);c=vec3(m);}
  else if(uFilt<3.5&&uFilt>2.5){c=pow(c,vec3(1.08,1.,.88))*vec3(.92,1.,1.08);}
  else if(uFilt>3.5){float m=dot(c,vec3(.3,.59,.11));c=mix(vec3(m),c,1.35);c=floor(c*9.+.5)/9.;c=mix(c,c*vec3(1.04,.98,.92),.5);}
  vec2 v=(vUv-.5)*vec2(1.,.82); c*=1.-(.40+.12*step(.5,uFilt))*pow(dot(v,v)*2.,1.2);
  c+=(hash12(gl_FragCoord.xy+fract(uTime*7.)*91.)-.5)/200.;             // 抖一点噪点，天上不出色阶
  o=vec4(c,1.);}`);
const post = { w: 0, h: 0, kBloom: .16, kRays: 1.3, kThr: 2.4 };   // 三个旋钮：泛光强度、光束强度、多亮才溢光
function rt(w, h) { const t = gl.createTexture(); gl.activeTexture(gl.TEXTURE4); gl.bindTexture(gl.TEXTURE_2D, t);
  gl.texStorage2D(gl.TEXTURE_2D, 1, gl.RGBA16F, w, h);
  for (const [k, v] of [[gl.TEXTURE_MIN_FILTER, gl.LINEAR], [gl.TEXTURE_MAG_FILTER, gl.LINEAR], [gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE], [gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE]]) gl.texParameteri(gl.TEXTURE_2D, k, v);
  const f = gl.createFramebuffer(); gl.bindFramebuffer(gl.FRAMEBUFFER, f); gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, t, 0);
  return { t, f, w, h }; }
function postSize(w, h) {
  if (post.w === w && post.h === h) return; post.w = w; post.h = h;
  const del = o => { if (o) { gl.deleteTexture(o.t); gl.deleteFramebuffer(o.f); } };
  if (post.ms) { gl.deleteFramebuffer(post.ms); gl.deleteRenderbuffer(post.msC); gl.deleteRenderbuffer(post.msD); }
  del(post.scene); if (post.depth) gl.deleteTexture(post.depth); (post.mips || []).forEach(del); del(post.mask); del(post.rays);
  const samples = Math.min(4, Math.max(0, ...(gl.getInternalformatParameter(gl.RENDERBUFFER, gl.RGBA16F, gl.SAMPLES) || [0])));
  post.ms = gl.createFramebuffer(); gl.bindFramebuffer(gl.FRAMEBUFFER, post.ms);
  post.msC = gl.createRenderbuffer(); gl.bindRenderbuffer(gl.RENDERBUFFER, post.msC); gl.renderbufferStorageMultisample(gl.RENDERBUFFER, samples, gl.RGBA16F, w, h);
  gl.framebufferRenderbuffer(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.RENDERBUFFER, post.msC);
  post.msD = gl.createRenderbuffer(); gl.bindRenderbuffer(gl.RENDERBUFFER, post.msD); gl.renderbufferStorageMultisample(gl.RENDERBUFFER, samples, gl.DEPTH_COMPONENT24, w, h);
  gl.framebufferRenderbuffer(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.RENDERBUFFER, post.msD);
  post.scene = rt(w, h); post.mips = [];
  post.depth = gl.createTexture(); gl.activeTexture(gl.TEXTURE8); gl.bindTexture(gl.TEXTURE_2D, post.depth); gl.texStorage2D(gl.TEXTURE_2D, 1, gl.DEPTH_COMPONENT24, w, h);
  gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.NEAREST); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.NEAREST);
  gl.bindFramebuffer(gl.FRAMEBUFFER, post.scene.f); gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.TEXTURE_2D, post.depth, 0);
  for (let i = 1, mw = w, mh = h; i <= 6; i++) { mw = Math.max(1, mw >> 1); mh = Math.max(1, mh >> 1); post.mips.push(rt(mw, mh)); }
  post.mask = rt(Math.max(1, w >> 2), Math.max(1, h >> 2)); post.rays = rt(post.mask.w, post.mask.h);
  gl.bindFramebuffer(gl.FRAMEBUFFER, null);
}
function pass(pr, dst, src, set) {
  gl.bindFramebuffer(gl.FRAMEBUFFER, dst ? dst.f : null); gl.viewport(0, 0, dst ? dst.w : post.w, dst ? dst.h : post.h);
  gl.useProgram(pr.p); gl.activeTexture(gl.TEXTURE4); gl.bindTexture(gl.TEXTURE_2D, src.t); gl.uniform1i(pr.u.uSrc, 4);
  if (pr.u.uTx) gl.uniform2f(pr.u.uTx, 1 / src.w, 1 / src.h);
  if (set) set(pr.u); gl.drawArrays(gl.TRIANGLES, 0, 3);
}
function postProcess(vp, eye) {
  const w = post.w, h = post.h;
  gl.bindFramebuffer(gl.READ_FRAMEBUFFER, post.ms); gl.bindFramebuffer(gl.DRAW_FRAMEBUFFER, post.scene.f);
  gl.blitFramebuffer(0, 0, w, h, 0, 0, w, h, gl.COLOR_BUFFER_BIT | (photo.on && photo.dof ? gl.DEPTH_BUFFER_BIT : 0), gl.NEAREST);
  gl.bindFramebuffer(gl.READ_FRAMEBUFFER, null); gl.bindFramebuffer(gl.DRAW_FRAMEBUFFER, null);
  gl.disable(gl.DEPTH_TEST); gl.disable(gl.BLEND); gl.bindVertexArray(skyVao);
  const M = post.mips;
  pass(postPre, M[0], post.scene, u => gl.uniform1f(u.uThr, post.kThr));
  for (let i = 1; i < M.length; i++) pass(postDown, M[i], M[i - 1]);
  gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE);
  for (let i = M.length - 1; i > 0; i--) pass(postUp, M[i - 1], M[i], u => gl.uniform1f(u.uK, 1));
  gl.disable(gl.BLEND);
  // 太阳在屏幕上的位置
  const sp = [eye[0] + env.sun[0] * 1e4, eye[1] + env.sun[1] * 1e4, eye[2] + env.sun[2] * 1e4], m = vp;
  const cx = m[0] * sp[0] + m[4] * sp[1] + m[8] * sp[2] + m[12], cy = m[1] * sp[0] + m[5] * sp[1] + m[9] * sp[2] + m[13], cw = m[3] * sp[0] + m[7] * sp[1] + m[11] * sp[2] + m[15];
  const sunUv = cw > 0 ? [cx / cw * .5 + .5, cy / cw * .5 + .5] : [.5, -9], facing = cw > 0 ? sstep(1.6, .7, Math.max(Math.abs(sunUv[0] - .5), Math.abs(sunUv[1] - .5)) * 2) : 0;
  const raysK = facing * (1 - env.snow * .85) * (1 - env.night * .75) * Q.rays;
  if (raysK > .001) {
    pass(postMask, post.mask, post.scene, u => { gl.uniform2fv(u.uSunUv, sunUv); gl.uniform1f(u.uAsp, w / h); });
    pass(postRays, post.rays, post.mask, u => { gl.uniform2fv(u.uSunUv, sunUv); gl.uniform1f(u.uLen, .85); });
  }
  const u = common(postFinal, eye);
  gl.bindFramebuffer(gl.FRAMEBUFFER, null); gl.viewport(0, 0, w, h);
  gl.activeTexture(gl.TEXTURE4); gl.bindTexture(gl.TEXTURE_2D, post.scene.t); gl.uniform1i(u.uSrc, 4);
  gl.activeTexture(gl.TEXTURE5); gl.bindTexture(gl.TEXTURE_2D, M[0].t); gl.uniform1i(u.uBloom, 5);
  gl.activeTexture(gl.TEXTURE6); gl.bindTexture(gl.TEXTURE_2D, post.rays.t); gl.uniform1i(u.uRays, 6);
  gl.activeTexture(gl.TEXTURE8); gl.bindTexture(gl.TEXTURE_2D, post.depth); gl.uniform1i(u.uDepth, 8); gl.uniform2f(u.uPxl, 1 / w, 1 / h);
  gl.uniform1f(u.uDof, photo.on && photo.dof ? photo.aper * h / 720 : 0); gl.uniform1f(u.uFocus, photo.focus); gl.uniform1f(u.uFilt, photo.on ? photo.filt : 0);
  gl.uniform1f(u.uBloomK, post.kBloom); gl.uniform1f(u.uRaysK, raysK * post.kRays); gl.uniform1f(u.uGrade, 1 - env.night * .6);
  gl.drawArrays(gl.TRIANGLES, 0, 3);
}

// ───────────────────────── 时间和天气：挪一下太阳 ─────────────────────────
// 十二月的留寿都：太阳最高也只有 24°，早上从东南边低低地升起。T 跳到下一个时段，L 让时间自己走
const TIMES = [{ name: '晨光', clock: 8.17 }, { name: '上午', clock: 10.33 }, { name: '正午', clock: 12.0 }, { name: '黄昏', clock: 15.4 },
  { name: '粉霞', clock: 16.1 }, { name: '夜滑', clock: 18.5 }, { name: '月夜', clock: 22.5 }];
const LAT = 42.8 * Math.PI / 180, DEC = -22.9 * Math.PI / 180, NOON = 11.47;
function sunAt(clock) {                               // 按真实的纬度和日期算太阳高度、方位
  const H = (clock - NOON) * 15 * Math.PI / 180, se = Math.sin(LAT) * Math.sin(DEC) + Math.cos(LAT) * Math.cos(DEC) * Math.cos(H), el = Math.asin(se);
  let A = Math.acos(clamp((Math.sin(DEC) - se * Math.sin(LAT)) / (Math.cos(el) * Math.cos(LAT) || 1e-6), -1, 1)); if (H > 0) A = 2 * Math.PI - A;
  return { el: el * 180 / Math.PI, az: A * 180 / Math.PI };
}
const WEATHER = [{ name: '晴', fog: .000028, snow: 0, cloud: .5 }, { name: '小雪', fog: .00022, snow: .45, cloud: 1.5 }, { name: '大雪', fog: .0011, snow: 1, cloud: 2.2 }];
// 每个太阳高度一组颜色：天顶、地平线、阳光、天光（影子的颜色就是天光）
const KEYS = [
  [-8, [.012, .02, .06], [.04, .06, .12], [0, 0, 0], [.03, .045, .09]],
  [-3, [.10, .14, .36], [.95, .52, .50], [.55, .26, .24], [.26, .25, .44]],
  [6, [.02, .08, .36], [.86, .68, .46], [3.3, 1.95, .90], [.085, .18, .37]],
  [15, [.03, .13, .50], [.70, .80, .94], [3.0, 2.5, 1.9], [.11, .235, .46]],
  [30, [.09, .27, .74], [.68, .81, .97], [2.8, 2.6, 2.3], [.24, .385, .66]]];
const env = { ti: 0, wi: 0, clock: 7.6 + Math.random() * 6.4   /* 打开时是晴朗的白天：封面要看得见羊蹄山；开始滑以后时间和天气照常走 */, flow: true, lights: 0, bakedSun: null, sun: [0, 1, 0], sunCol: [1, 1, 1], zen: [0, 0, 0], hor: [0, 0, 0], amb: [0, 0, 0], night: 0, exp: .8, fog: 0, snow: 0, cloud: 1, sea: 1, petal: 1 };
// —— 镜头不钻进东西里：缆车站木屋、树冠、标杆，碰到就从侧面推出去 ——
const huts = [];
function camPush(p) {
  if (!huts.length) for (const l of D.lifts) if (l.towers && l.towers.length) for (const t of [l.towers[0], l.towers[l.towers.length - 1]]) huts.push({ x: t.x, z: t.z, fx: l.dir[0], fz: l.dir[1], top: t.g + 7.4 });   // 缆车塔建好以后才有
  for (const h of huts) { const dx = p[0] - h.x, dz = p[2] - h.z; if (Math.abs(dx) > 12 || Math.abs(dz) > 12 || p[1] > h.top + 1) continue;
    const f = dx * h.fx + dz * h.fz, sd = dx * h.fz - dz * h.fx, ef = 5.9 - Math.abs(f), es = 4.6 - Math.abs(sd);
    if (ef > 0 && es > 0) { if (es < ef) { const k = (Math.sign(sd) || 1) * es; p[0] += h.fz * k; p[2] -= h.fx * k; } else { const k = (Math.sign(f) || 1) * ef; p[0] += h.fx * k; p[2] += h.fz * k; } } }
  const ci = Math.round((p[0] - DET.x0) / CELL - .5), cj = Math.round((p[2] - DET.z0) / CELL - .5);
  for (let j = cj - 2; j <= cj + 2; j++) for (let i = ci - 2; i <= ci + 2; i++) {
    if (i < 0 || j < 0 || i >= NX || j >= NZ) continue; const o = j * NX + i, tx = treeX[o]; if (tx !== tx) continue;
    const dx = p[0] - tx, dz = p[2] - treeZ[o], d = Math.hypot(dx, dz), gy = hAt(tx, treeZ[o]), rr = 3.2 * clamp(1 - (p[1] - gy) / 16, .15, 1);   // 树冠下面宽、上面窄
    if (d < rr) { const k = (rr - d) / (d || 1); p[0] += dx * k; p[2] += dz * k; } }
  return p;
}
// —— 天上的事：每天掷一次骰子，决定今天有没有极光、火烧云、彩虹、日晕；夜里随机划过流星 ——
const sky = { day: -1, ev: null, cu: 0, aur: 0, fire: 0, bow: 0, halo: 0, met: null, said: {} };
function skyTick(dt) {
  const c = env.clock, day = Math.floor(env.days || 0);
  if (sky.day !== day) { const r = Math.random; sky.day = day; sky.said = {};
    sky.ev = { aur: r() < .6 ? .6 + .6 * r() : 0, fireM: r() < .65 ? 1 : .3, fireE: r() < .75 ? 1 : .35, cu: .35 + .65 * r(), bow: r() < .5 ? 9 + 5 * r() : -1, halo: r() < .5 ? 8.5 + 6 * r() : -1 }; }
  const e = sky.ev, el = sunAt(c).el, win = (t0, len) => t0 < 0 ? 0 : sstep(t0, t0 + .3, c) * sstep(t0 + len, t0 + len - .3, c);
  const tw = sstep(-7, -2, el) * sstep(9, 2, el); sky.cu = e.cu;                          // 日出日落前后那一段
  const go = (k, v, msg) => { if (v > .45 && !sky.said[k]) { sky.said[k] = 1; if (R.mode === 'ski') trick(msg, 2.2); } };
  sky.aur += ((e.aur * env.night) - sky.aur) * Math.min(1, dt * .5); go('aur', sky.aur, '北边的天上：极光');
  sky.fire = tw * (c < 12 ? e.fireM : e.fireE) * (1 - env.snow); go('fire' + (c < 12), sky.fire, c < 12 ? '朝霞烧起来了' : '火烧云');
  sky.bow = win(e.bow, 1.6) * (1 - env.snow) * (1 - env.night) * .9; go('bow', sky.bow, '身后：彩虹');
  sky.halo = win(e.halo, 2) * (1 - env.night) * (1 - env.snow); go('halo', sky.halo, '太阳周围：日晕和幻日');
  if (sky.met) { sky.met.t += dt / sky.met.d; const t = sky.met.t; if (t > 1) sky.met = null; else { sky.met.k = Math.sin(Math.PI * t) * env.night * (1 - env.snow);
      const h = sky.met.p0.map((v, i) => v + sky.met.v[i] * t); sky.met.a = norm(h); sky.met.b = norm(h.map((v, i) => v - sky.met.v[i] * .35)); } }
  else if (env.night > .6 && Math.random() < dt / 6) { const a = Math.random() * 6.283, el0 = .35 + Math.random() * .5, ang = a + 1.2 + Math.random() * 2;
    sky.met = { t: 0, d: .5 + Math.random() * .7, k: 0, p0: [Math.cos(a) * Math.cos(el0), Math.sin(el0), Math.sin(a) * Math.cos(el0)], v: [Math.cos(ang) * .45, -.25 - Math.random() * .2, Math.sin(ang) * .45], a: [0, 1, 0], b: [0, 1, 0] }; }
}
function setEnv(sync = true) {
  const w = WEATHER[env.wi], S = sunAt(env.clock), elD = S.el;
  const nk = sstep(-2, -9, elD);                       // 0 = 白天，1 = 夜里（月光）
  const e = clamp(elD, -8, 30); let k = 0; while (k < KEYS.length - 2 && e > KEYS[k + 1][0]) k++;
  const a = KEYS[k], b = KEYS[k + 1], f = clamp((e - a[0]) / (b[0] - a[0]), 0, 1), mix = i => a[i].map((v, j) => lerp(v, b[i][j], f));
  env.zen = mix(1); env.hor = mix(2); env.sunCol = mix(3); env.amb = mix(4);
  env.sunCol = env.sunCol.map((v, i) => lerp(v, [.085, .115, .2][i], nk)); env.amb = env.amb.map((v, i) => lerp(v, [.016, .024, .052][i], nk));   // 月光下的雪是暗蓝的，灯下才亮
  env.night = nk; env.exp = lerp(lerp(.58, .70, sstep(4, 20, elD)), .82, nk);   // 太阳低的时候压暗一点，逆光更有戏
  const dir = (az, el) => { az *= Math.PI / 180; el *= Math.PI / 180; return [Math.sin(az) * Math.cos(el), Math.sin(el), -Math.cos(az) * Math.cos(el)]; };
  env.sun = nk < .5 ? dir(S.az, Math.max(elD, 2)) : dir(205, 40);
  const g = w.snow;                                   // 下雪时天色发灰、阳光变弱
  if (g) { const grey = mul(add(env.hor, env.zen), .5).map((v, i) => lerp(lerp(v, .62, .6), [.03, .04, .06][i], nk));
    env.zen = env.zen.map((v, i) => lerp(v, grey[i], g * .9)); env.hor = env.hor.map((v, i) => lerp(v, grey[i] * 1.12, g * .9));
    env.sunCol = mul(env.sunCol, 1 - g * .8); env.amb = env.amb.map((v, i) => lerp(v, grey[i] * .85, g * .8)); }
  const c = env.clock, sea = c < 10 ? 1 : c < 12 ? lerp(1, .72, (c - 10) / 2) : c < 16 ? lerp(.72, .9, (c - 12) / 4) : .9;   // 云海一直都在：中午薄一点
  env.fog = w.fog; env.snow = w.snow; env.cloud = w.cloud; env.sea = sea * (1 - w.snow); env.petal = w.snow ? 1 : .45;   // 晴天花瓣稀一点，不把天空塞满；下雪时樱花雪最密
  const ski = c >= 12 && c < 21.5 ? 1 - sstep(21, 21.5, c) : 0;   // 夜滑只开到晚上九点半；黎明前灯是关的，只有月光
  env.lights = sstep(-3, -7, elD) * ski;                    // 天黑了，夜滑雪道的灯一盏盏亮起来
  // 太阳挪动够多才重算山影；拖动时间时慢慢算，不卡画面
  const moved = !env.bakedSun || dot(env.bakedSun, env.sun) < .99995;
  if (moved) { if (sync) { bakeShade(); } else if (!bakeJob) startBake(); }
  const name = nk > .5 ? (c >= 17 && c < 23.5 ? '夜滑' : c < 4.5 || c >= 23.5 ? '月夜' : '黎明前') : c < 12 ? (elD < 6 ? '晨光' : c < 11.2 ? '上午' : '正午') : c < 13 ? '正午' : elD > 7 ? '午后' : elD > 0 ? '黄昏' : '粉霞';   // 按太阳高度叫时辰
  const hh = Math.floor(c), mm = Math.floor((c - hh) * 60);
  $('h-time').textContent = hh + ':' + String(mm).padStart(2, '0'); $('h-weather').textContent = w.name + ' · ' + name + (env.flow ? '' : ' · 定格');
}
// 山自己投下的影子：顺着阳光往回走，被山挡住就是阴影
let bakeJob = null;
function bakeRow(j, L) {
  const hl = Math.hypot(L[0], L[2]) || 1e-6, dx = L[0] / hl, dz = L[2] / hl, tan = L[1] / hl, top = DET.max + 5, step = 24;
  for (let i = 0; i < SNX; i++) {
    const x = DET.x0 + i * 2 * CELL, z = DET.z0 + j * 2 * CELL, y0 = DET.h[Math.min(j * 2, NZ - 1) * NX + Math.min(i * 2, NX - 1)] + 2; let lit = 255;
    for (let s = step; s < 4000; s += step) {
      const y = y0 + tan * s; if (y > top) break; const px = x + dx * s, pz = z + dz * s; if (!inDet(px, pz)) break;
      const d = hGrid(DET, px, pz) - y; if (d > 0) { lit = Math.max(0, 255 - d * 60); if (lit === 0) break; }
    }
    shadeData[j * SNX + i] = lit;
  }
}
function uploadShade() { gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D, shadeTex); gl.pixelStorei(gl.UNPACK_ALIGNMENT, 1); gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, 0, SNX, SNZ, gl.RED, gl.UNSIGNED_BYTE, shadeData); }
function bakeShade() { bakeJob = null; const L = env.sun.slice(); for (let j = 0; j < SNZ; j++) bakeRow(j, L); env.bakedSun = L; uploadShade(); }
function startBake() { bakeJob = { L: env.sun.slice(), j: 0, data: shadeData.slice() }; }
function bakeStep(rows) {                              // 每帧算几行，算完一起换上，免得画面一半新一半旧
  if (!bakeJob) return; const keep = shadeData.slice(0); shadeData.set(bakeJob.data);
  for (let r = 0; r < rows && bakeJob.j < SNZ; r++) bakeRow(bakeJob.j++, bakeJob.L);
  bakeJob.data.set(shadeData); shadeData.set(keep);
  if (bakeJob.j >= SNZ) { shadeData.set(bakeJob.data); env.bakedSun = bakeJob.L; bakeJob = null; uploadShade(); }
}

// ───────────────────────── 夜滑的灯 ─────────────────────────
// 山下几条较低的雪道晚上开灯：沿雪道两边每 55 米一根灯杆。灯光烘进一张图，雪面和树都去查它
const lamps = [], lampData = new Uint8Array(NX * NZ);
for (const p of D.pistes) {
  if (p.top > 712) continue; let acc = 0, side = 1;
  for (let s = 0; s + 1 < p.pts.length; s++) {
    const [ax, az] = p.pts[s], [bx, bz] = p.pts[s + 1], L = Math.hypot(bx - ax, bz - az), dx = (bx - ax) / L, dz = (bz - az) / L;
    for (; acc < L; acc += 55) { const x = ax + dx * acc + dz * side * (p.hw + 3), z = az + dz * acc - dx * side * (p.hw + 3); if (inDet(x, z)) lamps.push({ x, z, g: hAt(x, z) }); side = -side; }
    acc -= L;
  }
}
{ const lf = new Float32Array(NX * NZ);
  for (const l of lamps) { const ci = Math.round((l.x - DET.x0) / CELL), cj = Math.round((l.z - DET.z0) / CELL);
    for (let j = cj - 6; j <= cj + 6; j++) for (let i = ci - 6; i <= ci + 6; i++) { if (i < 0 || j < 0 || i >= NX || j >= NZ) continue;
      const d = Math.hypot(DET.x0 + i * CELL - l.x, DET.z0 + j * CELL - l.z); lf[j * NX + i] += 1 / (1 + (d / 16) ** 2) * sstep(60, 30, d); } }
  for (let o = 0; o < lf.length; o++) lampData[o] = Math.min(255, lf[o] * 255); }
tex(7, NX, NZ, gl.R8, gl.RED, gl.UNSIGNED_BYTE, lampData, gl.LINEAR);
// 雪道边的标杆：橙黑两截，22 米一根，两边都有（雪道的宽度来自 OSM）
const poles = [];
for (const p of D.pistes) { let acc = 0;
  for (let s = 0; s + 1 < p.pts.length; s++) { const [ax, az] = p.pts[s], [bx, bz] = p.pts[s + 1], L = Math.hypot(bx - ax, bz - az), dx = (bx - ax) / L, dz = (bz - az) / L;
    for (; acc < L; acc += 22) for (const sd of [1, -1]) { const x = ax + dx * acc + dz * sd * (p.hw + 1.5), z = az + dz * acc - dx * sd * (p.hw + 1.5); if (inDet(x, z)) poles.push({ x, z, g: hAt(x, z), k: hash2(x | 0, z | 0) }); }
    acc -= L; } }
function drawPoles(cam) {
  for (const q of poles) { if (Math.abs(q.x - cam[0]) > 320 || Math.abs(q.z - cam[2]) > 320 || Math.hypot(q.x - cam[0], q.z - cam[2]) < 2.5) continue;   // 贴着镜头的那根不画，免得糊一脸
    const t = .12 * (q.k - .5);
    limb(boxes, [q.x, q.g - .3, q.z], [q.x + t, q.g + .9, q.z], .07, .07, [1, 0, 0], [.04, .04, .045], .4);
    limb(boxes, [q.x + t, q.g + .9, q.z], [q.x + t * 1.6, q.g + 1.7, q.z], .07, .07, [1, 0, 0], [1, .32, .04], .5); }
}
function drawLamps(cam) {
  const on = env.lights, head = on > .05 ? [1, .74, .46] : [.5, .5, .5];
  for (const l of lamps) { if (Math.hypot(l.x - cam[0], l.z - cam[2]) > 1600) continue;
    limb(boxes, [l.x, l.g - 1, l.z], [l.x, l.g + 9, l.z], .16, .16, [1, 0, 0], STEEL, 1);
    limb(boxes, [l.x, l.g + 9, l.z], [l.x, l.g + 9.5, l.z], .7, .45, [1, 0, 0], head, 1 + on * 7); }      // gloss 大于 1 = 自己发光
}

// ───────────────────────── 缆车 ─────────────────────────
for (const l of D.lifts) {
  const [a, b] = l.pts, L = Math.hypot(b[0] - a[0], b[1] - a[1]), n = Math.max(2, Math.round(L / 115));
  l.len = L; l.dir = [(b[0] - a[0]) / L, (b[1] - a[1]) / L]; l.towers = [];
  for (let i = 0; i <= n; i++) { const s = L * i / n, x = a[0] + l.dir[0] * s, z = a[1] + l.dir[1] * s; l.towers.push({ s, x, z, g: hAt(x, z), y: hAt(x, z) + (i === 0 || i === n ? 6 : 12) }); }
  l.at = s => { s = clamp(s, 0, L); const k = Math.min(n - 1, Math.floor(s / L * n)), t0 = l.towers[k], t1 = l.towers[k + 1], f = (s - t0.s) / (t1.s - t0.s); return [a[0] + l.dir[0] * s, lerp(t0.y, t1.y, f), a[1] + l.dir[1] * s]; };
  l.gondola = l.type === 'gondola'; l.gap = l.gondola ? 70 : 38;
}
const UP = [0, 1, 0], STEEL = [.30, .32, .35], CABLE = [.10, .11, .12];
function drawLifts(cam, time) {
  for (const l of D.lifts) {
    const side = [l.dir[1], 0, -l.dir[0]], mid = l.at(l.len / 2);
    if (Math.hypot(mid[0] - cam[0], mid[2] - cam[2]) > l.len / 2 + 2600) continue;
    for (let i = 0; i < l.towers.length; i++) {
      const t = l.towers[i], top = [t.x, t.y, t.z];
      if (Math.hypot(t.x - cam[0], t.z - cam[2]) < 2600) {
        if (i === 0 || i === l.towers.length - 1) {                    // 缆车站：深色木屋，人字顶压着厚雪，夜里窗子透出暖光
          const D3 = [l.dir[0], 0, l.dir[1]], B0 = [t.x, t.g, t.z], at = (sd, y) => add(add(B0, mul(side, sd)), [0, y, 0]);
          limb(boxes, at(0, -1), at(0, 4.6), 6, 9, D3, [.11, .075, .055], 0);
          limb(boxes, at(0, 4.6), at(0, 6.0), 3.4, 9, D3, [.10, .07, .05], 0);
          for (const sd of [1, -1]) { limb(boxes, at(sd * 3.9, 4.15), at(0, 6.95), .55, 10.4, D3, [.95, .96, .99], 0);
            const lit = env.lights; limb(boxes, at(sd * 3.03, 1.9), at(sd * 3.03, 3.2), .08, 5.6, D3, lit > .05 ? [1, .66, .34] : [.05, .07, .09], lit > .05 ? 1.6 + lit * 1.6 : .9); }
          limb(boxes, at(0, -.2), at(0, .5), 6.6, 9.6, D3, [.93, .95, .98], 0); }
        else { limb(boxes, [t.x, t.g - 2, t.z], [t.x, t.y + .3, t.z], .55, .55, [1, 0, 0], STEEL, 1); limb(boxes, add(top, mul(side, -3)), add(top, mul(side, 3)), .3, .3, UP, STEEL, 1); }
      }
      if (i + 1 < l.towers.length) { const n = l.towers[i + 1], nt = [n.x, n.y, n.z]; for (const s of [-2.6, 2.6]) limb(boxes, add(top, mul(side, s)), add(nt, mul(side, s)), .09, .09, UP, CABLE, 0); }
    }
    const count = Math.floor(l.len / l.gap), off = (time * 5) % l.gap;
    for (let k = 0; k < count; k++) for (const dirn of [1, -1]) {
      const s = dirn > 0 ? k * l.gap + off : l.len - (k * l.gap + off), p = l.at(s);
      if (Math.hypot(p[0] - cam[0], p[2] - cam[2]) > 1800) continue;
      const q = add(p, mul(side, 2.6 * dirn));
      limb(boxes, q, add(q, [0, -1.6, 0]), .07, .07, [1, 0, 0], STEEL, 0);
      if (l.gondola) limb(boxes, add(q, [0, -1.6, 0]), add(q, [0, -3.9, 0]), 1.9, 2.3, [l.dir[0], 0, l.dir[1]], l.en.includes('Isola') ? [.80, .16, .12] : [.92, .70, .16], 1);
      else if (Math.hypot(p[0] - cam[0], p[2] - cam[2]) > 420) { limb(boxes, add(q, [0, -1.6, 0]), add(q, [0, -2.4, 0]), .12, 2.2, [l.dir[0], 0, l.dir[1]], [.16, .17, .2], 0); limb(boxes, add(q, [0, -2.45, 0]), add(q, [0, -2.55, 0]), .7, 2.2, [l.dir[0], 0, l.dir[1]], [.16, .17, .2], 0); }
      else {                                                         // 近处的吊椅：吊杆、带软垫的座和靠背、扶手、安全杆、脚踏
        const F = [l.dir[0] * dirn, 0, l.dir[1] * dirn], c = add(q, [0, -2.62, 0]), at = (f, y, sd) => add(add(c, mul(F, f)), add([0, y, 0], mul(side, sd))), seat = l.en.includes('Isola') ? [.62, .12, .1] : [.12, .2, .42];
        limb(boxes, q, at(-.36, .78, 0), .06, .06, F, STEEL, 1);
        limb(boxes, at(-.36, .78, -1.12), at(-.36, .78, 1.12), .06, .06, UP, STEEL, 1);
        limb(boxes, at(.02, -.02, 0), at(.02, .08, 0), .52, 2.1, side, seat, 0);
        limb(boxes, at(-.27, .06, 0), at(-.34, .72, 0), .08, 2.1, side, seat, 0);
        for (const sd of [-1.1, 1.1]) { limb(boxes, at(-.36, .78, sd), at(-.3, .05, sd), .05, .05, F, STEEL, 1); limb(boxes, at(-.25, .32, sd), at(.3, .32, sd), .05, .06, UP, STEEL, 1);
          limb(boxes, at(-.36, .95, sd * .9), at(.42, .55, sd * .9), .04, .04, UP, STEEL, 1); limb(boxes, at(.42, .55, sd * .9), at(.42, -.45, sd * .9), .04, .04, F, STEEL, 1); }
        limb(boxes, at(.42, .55, -.99), at(.42, .55, .99), .04, .04, UP, STEEL, 1); limb(boxes, at(.42, -.45, -.99), at(.42, -.45, .99), .07, .05, UP, STEEL, 1);
      }
    }
  }
}

// ───────────────────────── 滑雪的人 ─────────────────────────
const R = { x: 0, y: 0, z: 0, v: [0, 0, 0], th: 0, air: false, charge: 0, airT: 0, spin: 0, grab: 0, grabT: 0, popped: false, steer: 0, lean: 0, crouch: .3, fall: 0, brake: 0, tuck: 0, top: 0, piste: null, mode: 'title', lift: null, ls: 0 };
// 拍照模式：P 进出。时间停住，自由镜头，景深，滤镜
const FILTERS = ['原色', '胶片', '黑白', '冷调', '版画'];
const photo = { on: false, pos: [0, 0, 0], yaw: 0, pitch: 0, fov: 1, dof: true, aper: 6, focus: 8, filt: 0 };
function photoMode(on) {
  if (on && R.mode !== 'ski' && R.mode !== 'lift') return; photo.on = on; paused = on; show('hud', !on && R.mode !== 'title'); show('photo', on);
  if (on) { photo.pos = lastEye.slice(); const f = norm(sub(lastTgt, lastEye)); photo.yaw = Math.atan2(f[0], f[2]); photo.pitch = Math.asin(clamp(f[1], -1, 1)); photo.fov = fov; photo.focus = Math.max(2, vlen(sub([R.x, R.y + 1, R.z], lastEye))); }
  photoHint();
}
function photoHint() { $('photo-k').textContent = `滤镜：${FILTERS[photo.filt]}　景深：${photo.dof ? '开 · 对焦 ' + photo.focus.toFixed(1) + ' 米 · 光圈 ' + photo.aper.toFixed(0) : '关'}　视角：${Math.round(photo.fov * 57.3)}°`; }
let lastEye = [0, 0, 0], lastTgt = [0, 0, 1];
const VIEWS = ['电影视角', '追随视角', '远景视角', '第一人称'];
function nextView() { camMode = (camMode + 1) % 4; camPos = null; trick(VIEWS[camMode], 1.2); const b = $('h-view'); if (b) b.textContent = '视角：' + VIEWS[camMode]; }
function trick(t, d) { cueT = 0; cue(t); cueT = d; }
const keys = {}; let mouseMode = false, mouseSteer = 0, mouseDrag = false, touchSteer = 0, touchY = 0, lookYaw = 0, lookPitch = 0, camMode = 1, jumpQ = false;
const key = (...c) => c.some(k => keys[k]);
const parts = [], trail = []; let lastPiste = 0, sprayAcc = 0;
function startAt(pi) {
  const p = D.pistes[pi], a = p.pts[0], b = p.pts[Math.min(2, p.pts.length - 1)], d = norm([b[0] - a[0], 0, b[1] - a[1]]);
  const off = Math.min(70, Math.hypot(b[0] - a[0], b[1] - a[1]) * .6);   // 离开缆车站房一段再出发
  R.x = a[0] + d[0] * off; R.z = a[1] + d[2] * off; R.th = Math.atan2(d[0], d[2]);
  // 有些道（比如 Heavenly View）顶上是一长段 6° 左右的平台，出发后十几秒都只有十几公里时速。地形是真的不能改，
  // 所以沿着雪道中线往前找：前 260 米（且不超过全长三分之一）里第一处坡度到 9° 的地方，就从那儿的坡顶出发
  { let acc = 0, tot = 0; for (let i = 0; i + 1 < p.pts.length; i++) tot += Math.hypot(p.pts[i + 1][0] - p.pts[i][0], p.pts[i + 1][1] - p.pts[i][1]);
    const lim = Math.min(260, tot / 3); let found = false;
    for (let i = 0; i + 1 < p.pts.length && !found && acc < lim; i++) { const q0 = p.pts[i], q1 = p.pts[i + 1], L = Math.hypot(q1[0] - q0[0], q1[1] - q0[1]) || 1;
      for (let s = 0; s < L && acc + s < lim; s += 8) { if (acc + s < off) continue; const x = q0[0] + (q1[0] - q0[0]) * s / L, z = q0[1] + (q1[1] - q0[1]) * s / L, n = nAt(x, z), dir = [(q1[0] - q0[0]) / L, (q1[1] - q0[1]) / L];
        if (n[0] * dir[0] + n[2] * dir[1] > .156) { R.x = x; R.z = z; R.th = Math.atan2(dir[0], dir[1]); found = true; break; } }
      acc += L; } }
  R.y = hAt(R.x, R.z);
  { const n = nAt(R.x, R.z); if (Math.hypot(n[0], n[2]) > .03) { const dl = Math.atan2(n[0], n[2]); R.th = dl + clamp(wrapA(R.th - dl), -.6, .6); } }   // 出发时板头朝下山偏一点，像真人站起来滑出去
  R.v = [Math.sin(R.th) * 5.5, 0, Math.cos(R.th) * 5.5]; R.sw = false; R.steer = 0; ctl.aim = NaN; R.air = false; R.fall = 0; R.top = R.y; R.mode = 'ski'; lastPiste = pi; R.piste = pi; if (trail.length) trail.push([NaN]); camPos = null;
}
function spray(n, pos, vel, spread, size) {
  for (let i = 0; i < n && parts.length < PMAX; i++) parts.push({ p: [pos[0] + (Math.random() - .5) * .4, pos[1] + Math.random() * .2, pos[2] + (Math.random() - .5) * .4],
    v: [vel[0] + (Math.random() - .5) * spread, vel[1] + Math.random() * spread * .6, vel[2] + (Math.random() - .5) * spread], life: 1, k: .45 + Math.random() * .7, s: Math.max(.21, (size || 1) * (.5 + Math.random())), g: .8 + Math.random() * 3.2 });
  for (let i = 0; i < n * 2 && parts.length < PMAX; i++) parts.push({ p: [pos[0] + (Math.random() - .5) * .3, pos[1] + Math.random() * .2, pos[2] + (Math.random() - .5) * .3],   // 夹在里面的亮晶晶的雪粒
    v: [vel[0] * 1.2 + (Math.random() - .5) * spread * 1.4, vel[1] + Math.random() * spread, vel[2] * 1.2 + (Math.random() - .5) * spread * 1.4], life: 1, k: .9 + Math.random() * 1.2, s: .03 + Math.random() * .05, g: 5 + Math.random() * 4 });
}
// 新手辅助（默认开，G 键或暂停菜单切到「专业」）：转向更柔、自动顺着雪道、限速、自动绕树、撞树不摔
let assist = true; try { assist = localStorage.getItem('rusutsu.assist') !== '0'; } catch (e) {}
function setAssist(on) { assist = on; try { localStorage.setItem('rusutsu.assist', on ? '1' : '0'); } catch (e) {} const b = $('p-assist'); if (b) b.textContent = '操控：' + (on ? '辅助' : '专业'); trick('操控：' + (on ? '新手辅助' : '专业（原始物理）'), 1.6); }
const pdir = { t: 0, a: NaN, d: 1e9 };   // 最近那条雪道的下山方向，每 0.2 秒找一次
function pisteNear(p, x, z) {   // 到一条雪道中线的最近点：距离、所在段、段内位置
  const q = p.pts; let best = 1e9, bi = 0, bt = 0;
  for (let i = 0; i + 1 < q.length; i++) { const ax = q[i][0], az = q[i][1], bx = q[i + 1][0] - ax, bz = q[i + 1][1] - az, L2 = bx * bx + bz * bz || 1;
    const t = clamp(((x - ax) * bx + (z - az) * bz) / L2, 0, 1), dx = x - ax - bx * t, dz = z - az - bz * t, d = dx * dx + dz * dz;
    if (d < best) { best = d; bi = i; bt = t; } }
  return { d: Math.sqrt(best) - p.hw, i: bi, t: bt }; }
function pisteDirAt(x, z) {
  // 跟住自己正在滑的这条道：只有明显离开它（出了道边 18 米）才换成最近的那条，不会在岔口被旁边的高级道「吸」过去
  let pi = R.piste === undefined ? lastPiste : R.piste, r = pisteNear(D.pistes[pi], x, z);
  if (r.d > 18) { let bd = 1e9; D.pistes.forEach((p, k) => { const o = pisteNear(p, x, z); if (o.d < bd) { bd = o.d; pi = k; r = o; } }); }
  R.piste = pi; const q = D.pistes[pi].pts;
  const cx = q[r.i][0] + (q[r.i + 1][0] - q[r.i][0]) * r.t, cz = q[r.i][1] + (q[r.i + 1][1] - q[r.i][1]) * r.t;
  let k = r.i + 1; while (k < q.length - 1 && Math.hypot(q[k][0] - cx, q[k][1] - cz) < 28) k++;   // 往前看 28 米：顺着道的大方向，不被每一小段的折线带歪
  if (Math.hypot(q[k][0] - cx, q[k][1] - cz) < 8) { const L = q.length - 1; k = L; pdir.a = Math.atan2(q[L][0] - q[L - 1][0], q[L][1] - q[L - 1][1]); } else
  pdir.a = Math.atan2(q[k][0] - cx, q[k][1] - cz); pdir.d = r.d; pdir.cx = cx; pdir.cz = cz; }
function treeNudge() {   // 前方几米有树就往旁边让
  const fx = Math.sin(travelTh()), fz = Math.cos(travelTh()), ci = Math.round((R.x - DET.x0) / CELL - .5), cj = Math.round((R.z - DET.z0) / CELL - .5); let push = 0;
  for (let j = cj - 3; j <= cj + 3; j++) for (let i = ci - 3; i <= ci + 3; i++) {
    if (i < 0 || j < 0 || i >= NX || j >= NZ) continue; const o = j * NX + i, tx = treeX[o]; if (tx !== tx) continue;
    const dx = tx - R.x, dz = treeZ[o] - R.z, ahead = dx * fx + dz * fz, lat = dx * fz - dz * fx;   // lat > 0：树在左边，往右让
    if (ahead > .5 && ahead < 9 && Math.abs(lat) < 1.8) push += (lat >= 0 ? 1 : -1) * (1.8 - Math.abs(lat)) / 1.8 * (1 - ahead / 9); }
  return clamp(push, -1, 1); }
const travelTh = () => R.th + ((R.sw || 0) ? Math.PI : 0);   // 前进方向：反脚（switch）时是板尾那头
const wrapA = a => Math.atan2(Math.sin(a), Math.cos(a));
// 辅助模式最多拐到离下山方向多少：快的时候可以刻过横切往上 30°（一条弧慢下来），慢到 11 km/h 以下就收回到略朝下的横切，不会停死在坡上
const upLim = () => 1.5 + .6 * clamp((vlen(R.v) - 3) / 4, 0, 1);
// 拖动 = 指方向：按住鼠标左键（或一根手指）左右拖，拖到哪儿就是想去的方向（镜头立刻跟着转过去），
// 板子再按真实的立刃/搓板物理往那个方向拐过去：慢了能拐急弯，快了弯就大，拐不过去也不会原地打转。
// 松手就保持当前路线。空中左右拖 = 转体，同样是指方向，拖多远转多少。
const ctl = { on: false, acc: 0, aim: NaN, kG: .0042, kA: .0085 };
function aimSteer(dt) {
  if (!ctl.on || R.fall > 0) { ctl.aim = NaN; ctl.acc = 0; return 0; }
  const tt = travelTh();
  if (ctl.aim !== ctl.aim) ctl.aim = tt;
  ctl.aim -= ctl.acc * (R.air ? ctl.kA : ctl.kG); ctl.acc = 0;
  if (R.air) return 0;
  let e = clamp(wrapA(ctl.aim - tt), -2.6, 2.6);                       // 拖得多就记住：一直拐到那个方向，是一条连续的弧
  if (assist) { const n = nAt(R.x, R.z); if (Math.hypot(n[0], n[2]) > .04) {   // 辅助：不会指向山顶；最多到横切再往上 30°
    const dl = Math.atan2(n[0], n[2]); const L = upLim(); let a = clamp(wrapA(tt + e - dl), -L, L);   /* 最多指到横切再往上 30°：拐上去一段弧线自然慢下来停住，停住后自动转回下山 */
    if (vlen(R.v) < 1.2 && Math.abs(a) > 1.1) a -= Math.sign(a) * Math.min(Math.abs(a) - 1.1, dt * 1.2);   // 横着停住了：慢慢把方向挪回下山，自己又滑起来
    e = wrapA(dl + a - tt); } }
  ctl.aim = tt + e;
  const yr = R.yawRate || 0;                                           // 带一点阻尼：快到目标时提前回刃，不会来回甩
  return clamp(-(clamp(e, -1.5, 1.5) * 2.6 - yr * .35), -1, 1);
}
function stepRider(dt) {
  const kb = (key('KeyD', 'ArrowRight') ? 1 : 0) - (key('KeyA', 'ArrowLeft') ? 1 : 0);
  let steerIn = clamp(kb || aimSteer(dt), -1, 1);       // 键盘或拖动（鼠标/手指），谁在动听谁的
  R.noSteer = Math.abs(steerIn) > .05 || ctl.on ? 0 : (R.noSteer || 0) + dt;   /* 按着拖但不动：就是想保持这个方向 */   // 松手后先保持当前路线，1.2 秒后才慢慢顺回雪道
  if (assist && !R.air) { pdir.t -= dt; if (pdir.t <= 0) { pdir.t = .2; pisteDirAt(R.x, R.z); }
    if (R.noSteer > .8 && pdir.a === pdir.a && pdir.d < 25 && R.fall <= 0) {   // 不打方向时慢慢顺回雪道下山方向
      const nn = nAt(R.x, R.z), dl = Math.atan2(nn[0], nn[2]), fl = Math.hypot(nn[0], nn[2]) > .03;      // dl：下山方向
      let want = pdir.a; if (fl && Math.cos(want - dl) < .1) want = dl + clamp(Math.atan2(Math.sin(want - dl), Math.cos(want - dl)), -1.2, 1.2);   // 雪道这段的方向朝上坡：改成斜着往下
      if (fl && vlen(R.v) < 2.5) want = dl + clamp(Math.atan2(Math.sin(want - dl), Math.cos(want - dl)), -.6, .6);   // 慢下来停住了：先把板头拧向下山起步
      const edge = clamp((pdir.d + 10) / 12, 0, 1);   // 靠近道边时朝雪道中线拐回来
      if (edge > 0) { const ac = Math.atan2(pdir.cx - R.x, pdir.cz - R.z), da = Math.atan2(Math.sin(ac - want), Math.cos(ac - want)); want += clamp(da, -1.1, 1.1) * edge; }
      const tt = travelTh(), e = Math.atan2(Math.sin(want - tt), Math.cos(want - tt)); if (Math.abs(e) < 2.2) steerIn = clamp(-e * 1.6, -.8, .8); }
    steerIn = clamp(steerIn + treeNudge() * .8, -1, 1); }
  // 停住了怎么重新滑起来：真人会跳一下把板头拧向下山。辅助模式停住 0.4 秒自动做；任何模式按 W 也会做
  R.stopT = !R.air && R.fall <= 0 && vlen(R.v) < 1.2 ? (R.stopT || 0) + dt : 0;
  if (!R.air) { const n0 = nAt(R.x, R.z); if (Math.hypot(n0[0], n0[2]) > .03) { const rel = wrapA(travelTh() - Math.atan2(n0[0], n0[2]));
    if (assist && Math.abs(rel) > upLim() && steerIn * rel <= 0) steerIn = Math.sign(rel) * clamp((Math.abs(rel) - upLim()) * 2, 0, .5);   /* 按住转弯是一条连续的弧：过了横切继续往上拐、越来越慢，到 120° 才收住 */     // 辅助：已经横过雪道了，不再往山上拐（往山上拐只会停死）
    if (R.stopT > (assist ? .4 : .15) && (assist || key('KeyW', 'ArrowUp')) && !key('KeyS', 'ArrowDown', 'GestB', 'MouseR')) { steerIn = clamp(rel * 1.5, -1, 1); if (ctl.on) ctl.aim = NaN; } } }
  const tuck = key('KeyW', 'ArrowUp', 'ShiftLeft', 'BtnGo'), brake = key('KeyS', 'ArrowDown', 'KeyC', 'MouseR', 'BtnBrake', 'GestB');
  if (R.fall > 0) { R.fall -= dt; R.v = mul(R.v, Math.max(0, 1 - dt * 4));
    // 摔完站起来：哪头朝下山哪头就是前面。以前撞树被弹回去会一直算"反脚"，板头明明朝下山却要把板尾拧 120° 才能走
    if (R.fall <= 0 && !R.air && vlen(R.v) < 2.5) { const n0 = nAt(R.x, R.z); if (Math.hypot(n0[0], n0[2]) > .03) R.sw = Math.cos(R.th - Math.atan2(n0[0], n0[2])) < 0; } }
  R.steer += (steerIn - R.steer) * Math.min(1, dt * (assist ? 3.6 : 7)); R.brake += ((brake ? 1 : 0) - R.brake) * Math.min(1, dt * 8); R.tuck += ((tuck ? 1 : 0) - R.tuck) * Math.min(1, dt * 6);
  const v = R.v, sp = vlen(v);
  if (!R.air) {
    const n = nAt(R.x, R.z);
    const g = [0, -9.81, 0], gt = sub(g, mul(n, dot(g, n))), slope = vlen(gt) / 9.81;   // slope = sin(坡度)
    // —— 真实转弯：板不能在雪上自由旋转 ——
    // 立刃转弯半径 = 板的侧切半径 × cos(立刃角)；但侧向加速度不能超过抓地/平衡上限（约 1.1 g），快的时候弯就得变大。
    // 慢的时候可以搓板（skid）转一点，但只能把板头往下山方向拧，过了横切再往上就转不动，只会减速停下、然后反脚往下滑。
    const vt = Math.abs(dot(v, [Math.sin(R.th), 0, Math.cos(R.th)])) + .001, sw = R.sw ? -1 : 1;
    const toe = R.steer * sw > 0, eMax = (toe ? 58 : 50) / 57.3, edgeA = Math.abs(R.steer) * eMax * (1 - R.tuck * .5);   // 正脚右转是脚尖刃，脚尖刃能压得更深
    R.edge = edgeA * Math.sign(R.steer);
    let w = 0;
    if (R.fall <= 0 && edgeA > .02) {
      const Rc = 7.8 * Math.cos(edgeA) / Math.max(.25, Math.sin(edgeA) * 1.6), wCarve = Math.min(vt / Rc, 1.1 * 9.81 / vt);
      const dl = Math.atan2(gt[0], gt[2]), tt = travelTh(), rel = Math.atan2(Math.sin(tt - dl), Math.cos(tt - dl));   // 前进方向和下山方向的夹角
      const toward = -Math.sign(R.steer) * Math.sign(rel) < 0;            // 这次转向是不是往下山方向拧
      const canPivot = toward ? (slope > .03 ? 1 : clamp(vt / 1.5, 0, 1)) : clamp(vt / 2.5, 0, 1) * (Math.abs(rel) < 1.75 ? 1 : 0);   // 停着时只能往下山方向挪板头起步，不能原地转
      const wSkid = (toward && vt < 1.5 ? 1.7 : .95 * clamp(1 - vt / 14, .15, 1)) * canPivot;   // 停着往下山拧板头：跳一下就转过去了
      // 刻滑 + 搓板加起来的侧向加速度也封顶在 1.2 g：以前两项各算各的，快的时候能到 1.5 g（真人早就被甩出去了）
      w = Math.sign(R.steer) * Math.min(wCarve + wSkid * Math.abs(R.steer), 1.2 * 9.81 / Math.max(vt, sp)) * (Math.abs(rel) > 1.75 && !toward ? clamp(vt / 3, 0, 1) : 1);
      R.skid = wSkid * Math.abs(R.steer) * vt; }
    else R.skid = 0;
    R.th -= w * dt; R.yawRate = -w;                                        // 转的是前进方向（反脚时同样往右拧就是往右）
    const dh = [Math.sin(R.th), 0, Math.cos(R.th)], F = norm(sub(dh, mul(n, dot(dh, n)))), S = cross(n, F);
    let vf = dot(v, F), vs = dot(v, S);
    let af = dot(gt, F); let ab = 0;
    if (assist) { const cap = tuck ? 21 : 15.5; ab = clamp((Math.abs(vf) - cap) / 4, 0, 1); }   // 辅助控速：超速时自己横板搓雪减速（看得见），不是凭空减速
    R.ab = ab; const bk = Math.max(R.brake, ab);
    const res = .035 * 9.81 * n[1] + (tuck ? .0013 : .0024) * vf * vf   /* 空气阻力 ½ρCdA/m：站着约 0.0024，蹲下约 0.0013 */ + bk * (4.2 + .012 * vf * vf) + (R.skid || 0) * .35;   // 搓板转弯也吃速度
    const skate = R.fall <= 0 && Math.abs(vf) < (assist ? 3.6 : 2.5) && (tuck ? slope < .06 : assist && slope < .1);   // 平地/缓上坡：后脚蹬雪往前挪（单板没有雪杖）；辅助模式自动蹬
    if (skate) af += 1.1 * sw + (assist ? .6 * sw : 0);
    if (!skate && af * sw < 0 && vf * sw < 1.2 && R.fall <= 0) { af = 0; vf *= Math.max(0, 1 - dt * 3); }   // 冲上坡慢下来：立刃卡住停在坡上，不会自己倒着滑（想走就把板头往下山拧）
    vf += af * dt; const dv = res * dt; vf = Math.abs(vf) <= dv ? 0 : vf - Math.sign(vf) * dv;
    if (vf * sw < -2) R.sw = !R.sw;                                       // 往板尾那头滑了：就是反脚（switch）
    vs += (dot(gt, S) - vs * 7) * dt;                                      // 板刃咬住雪，侧滑很快被吃掉
    if (R.brake > .6 && Math.abs(vf) < .8 && R.fall <= 0) { vf = 0; vs = 0; }   // 一直拉着刹车：横板立刃真的停住（以前会以 0.5 公里时速一直往下蹭）
    const slip = Math.abs(vs) + bk * Math.abs(vf) * .5 + (R.skid || 0) * .5 + Math.abs(R.edge || 0) * Math.abs(vf) * .08;
    const pi = clamp(Math.round((R.x - DET.x0) / CELL), 0, NX - 1) + clamp(Math.round((R.z - DET.z0) / CELL), 0, NZ - 1) * NX, powder = pisteD[pi] > 2 ? 2.2 : 1;
    // 每秒扬起多少团雪：刻滑、刹车时一大片，道外粉雪里直着滑也拖一条
    sprayAcc += (Math.min(110, slip > 1.2 && sp > 3 ? slip * 15 : 0) * powder + (powder > 1 && sp > 5 ? sp * 3.5 : 0)) * dt;
    const side = mul(S, -Math.sign(R.steer || vs) * (1.2 + slip * .25));
    while (sprayAcc >= 1) { sprayAcc--; const tail = -.5 - Math.random() * .6;
      spray(1, [R.x + Math.sin(R.th) * tail, R.y + .06, R.z + Math.cos(R.th) * tail], add(add(mul(v, .22), side), [0, 1.0 + slip * .15, 0]), 1.2 + slip * .25, .5 + Math.min(.7, slip * .06) + (powder - 1) * .5); }   // 雪从板尾往弯外甩出去、落在身后，不把人裹住   // 雪烟再大一圈：板尾扬起一道雪墙
    R.v = add(mul(F, vf), mul(S, vs));
    const nx = R.x + R.v[0] * dt, nz = R.z + R.v[2] * dt, hN = hAt(nx, nz), yBall = R.y + R.v[1] * dt - 4.9 * dt * dt;
    if (key('Space', 'BtnJump', 'Gest') && R.fall <= 0) R.charge = Math.min(1, R.charge + dt * 3);           // 按住空格蓄力，松开起跳（ollie）
    if (jumpQ && R.fall <= 0) { R.v[1] += 3.0 + 1.0 * R.charge;   /* 真实的 ollie 0.4–0.8 m：轻点约 0.45 m，蓄满约 0.8 m（v²/2g） */ R.air = true; R.y += R.v[1] * dt; R.popped = true; R.charge = 0; thump(.4); }
    else if (yBall > hN + .10 && sp > 7) { R.air = true; R.y = yBall; R.v[1] -= 9.81 * dt; }
    else R.y = hN;
    R.x = nx; R.z = nz;
    if (sp > 1.5 && (!trail.length || Math.hypot(R.x - trail[trail.length - 1][0], R.z - trail[trail.length - 1][2]) > .5)) {   // 板痕：横在前进方向上；板横着搓雪时痕更宽更浅，立刃刻滑时窄而深
      const nn = nAt(R.x, R.z), vh = norm([R.v[0], 0, R.v[2]]), Sv = norm(cross(nn, vh)), skid = Math.abs(Math.sin(R.th - Math.atan2(R.v[0], R.v[2])));
      trail.push([R.x, R.y, R.z, Sv[0], Sv[1], Sv[2], powder > 1 ? 1 : 0, .12 + skid * .62 + (powder > 1 ? .12 : 0), clamp((R.edge || 0) * 1.6, -1, 1) * (1 - skid), skid]); if (trail.length > TRAIL_MAX) trail.shift(); }
  } else {
    // 空中：A/D 转体，W 抓板
    const aimA = ctl.on && ctl.aim === ctl.aim, spin = aimA ? -clamp((ctl.aim - travelTh()) * 9, -5.2, 5.2) * dt : R.steer * dt * 4.6; R.th -= spin; R.spin += Math.abs(spin); R.airT += dt;
    R.grab += ((key('KeyW', 'ArrowUp', 'MouseR', 'BtnGo') || (assist && R.airT > .3 && R.y - hAt(R.x, R.z) > 1.1) ? 1 : 0) - R.grab)   /* 辅助：跳得够高就自动抓板 */ * Math.min(1, dt * 10); if (R.grab > .7) R.grabT += dt;
    R.v[1] -= 9.81 * dt; R.x += R.v[0] * dt; R.z += R.v[2] * dt; R.y += R.v[1] * dt;
    const h = hAt(R.x, R.z);
    if (R.y <= h) { R.y = h; const n = nAt(R.x, R.z), vn = dot(R.v, n); if (vn < 0) R.v = sub(R.v, mul(n, vn)); R.air = false; R.landK = clamp(-vn / 8, .3, 1); { const n0 = Math.min(36, -vn * 4) | 0, sd = norm(cross([0, 1, 0], [R.v[0], 0, R.v[2]]));   // 落地：雪从板两侧往外贴地溅开，不在人身上堆成一团
      for (const k of [1, -1]) spray(n0 >> 1, [R.x + sd[0] * k * .5, R.y, R.z + sd[2] * k * .5], add(mul(R.v, .45), mul(sd, k * 2.2)), 2.2, .9); } if (vn < (assist ? -12 : -8.5)) R.fall = assist ? .7 : 1.2; if (trail.length) trail.push([NaN]);
      thump(Math.min(1, -vn / 9));
      // 落地：板和前进方向差太多就摔；正着或反脚（switch）落地都算
      const vh = Math.hypot(R.v[0], R.v[2]), vd = Math.atan2(R.v[0], R.v[2]), off = Math.acos(Math.abs(Math.cos(R.th - vd))) * 57.3;
      if (vh > 3 && off > (assist ? 70 : 48)) { R.fall = assist ? .6 : 1.2; trick('没站稳', 1.4); }
      else { if (vh > 3) { R.sw = Math.cos(R.th - vd) < 0; R.th = R.sw ? vd + Math.PI : vd; }
        const deg = Math.round(R.spin * 57.3 / 180) * 180, names = [];
        if (deg >= 180) names.push(deg + '°'); if (R.grabT > .4) names.push(key('KeyS', 'ArrowDown') ? 'Tail grab' : 'Indy grab'); if (!names.length && R.popped && R.airT > .5) names.push('Ollie');
        if (R.fall <= 0 && names.length) trick(names.join(' + ') + (Math.cos(R.th - vd) < 0 ? ' · 反脚落地' : ''), 1.6); }
      R.spin = R.airT = R.grabT = R.grab = 0; R.popped = false; ctl.aim = NaN; }
    else if (trail.length && trail[trail.length - 1].length > 1) trail.push([NaN]);
  }
  jumpQ = false; if (!R.air && !key('Space', 'BtnJump', 'Gest')) R.charge *= .9;
  // 撞树
  const ci = Math.round((R.x - DET.x0) / CELL - .5), cj = Math.round((R.z - DET.z0) / CELL - .5);
  for (let j = cj - 1; j <= cj + 1; j++) for (let i = ci - 1; i <= ci + 1; i++) {
    if (i < 0 || j < 0 || i >= NX || j >= NZ) continue; const o = j * NX + i, tx = treeX[o]; if (tx !== tx) continue;
    const dx = R.x - tx, dz = R.z - treeZ[o], d = Math.hypot(dx, dz);
    if (d < .75 && R.y < hAt(tx, treeZ[o]) + 6) { const k = (.76 - d) / (d || 1); R.x += dx * k; R.z += dz * k;
      if (assist) { const nx = dx / (d || 1), nz = dz / (d || 1), vn = R.v[0] * nx + R.v[2] * nz; if (vn < 0) { R.v[0] -= nx * vn; R.v[2] -= nz * vn; } R.v = mul(R.v, Math.pow(.8, dt * 60)); if (sp > 6 && time - (R.treeT || -9) > .8) { R.treeT = time; spray(14, [R.x, R.y + 3, R.z], [0, -.5, 0], 2.5, 1.4); } continue; }   // 擦树：树上的雪落下来一次，不是每帧一大团   // 辅助：擦着树滑过去，不摔
      if (sp > 5) { R.fall = 1.3; spray(70, [R.x, R.y + .5, R.z], [0, 2, 0], 5, 1.8); spray(50, [R.x, R.y + 4, R.z], [0, -.5, 0], 3, 2.2); } R.v = mul(R.v, sp > 5 ? -.12 : .3); }
  }
  const m = 60; R.x = clamp(R.x, DET.x0 + m, DET.x0 + DET.w - m); R.z = clamp(R.z, DET.z0 + m, DET.z0 + DET.d - m);
  if (R.y > R.top) R.top = R.y;
}
// 单板：左脚在前（regular）横站在板上。骨架用真人的关节长度：脚踩在固定器上，膝盖、手肘用两段 IK 解出来
const C = { board: [.06, .07, .09], boardTop: [.85, .62, .18], binding: [.03, .03, .035] };
// 每次打开随机一身。j 外套主色、j2 拼色、p 裤子、h 头盔、lens 镜片镀膜、face 护脸、d 拼色方式（见着色器）、y 拼色线高度、stripe 裤侧条（±1 哪条腿）
const OUTFITS = [
  { n: '夜行', j: [.030, .032, .038], j2: [.16, .17, .19], p: [.045, .047, .052], h: [.03, .03, .035], lens: [.95, .42, .10], face: [.03, .03, .035], d: 3, y: .36, stripe: 0, brd: 1 },
  { n: '骨白', j: [.74, .71, .64], j2: [.05, .055, .06], p: [.05, .052, .058], h: [.05, .05, .055], lens: [.20, .55, .95], face: [.05, .05, .055], d: 1, y: .40, stripe: 0, brd: 3 },
  { n: '苔绿', j: [.20, .26, .17], j2: [.62, .58, .46], p: [.50, .45, .34], h: [.10, .12, .09], lens: [.95, .35, .55], face: [.06, .07, .06], d: 2, stripe: 0, brd: 0 },
  { n: '雾紫', j: [.40, .34, .52], j2: [.80, .78, .76], p: [.07, .07, .09], h: [.82, .81, .80], lens: [.55, .25, .95], face: [.07, .07, .09], d: 1, y: .40, stripe: 0, brd: 1 },
  { n: '赤陶', j: [.62, .20, .06], j2: [.05, .05, .055], p: [.06, .06, .065], h: [.05, .05, .055], lens: [.85, .85, .90], face: [.05, .05, .055], d: 4, y: .10, stripe: 0, brd: 3 },
  { n: '冰蓝', j: [.36, .52, .62], j2: [.04, .06, .12], p: [.04, .06, .12], h: [.84, .84, .82], lens: [.98, .70, .15], face: [.04, .06, .12], d: 3, y: .36, stripe: 0, brd: 2 },
  { n: '芥黄', j: [.66, .46, .07], j2: [.10, .09, .08], p: [.12, .13, .09], h: [.09, .09, .08], lens: [.25, .85, .60], face: [.09, .09, .08], d: 2, stripe: 0, brd: 0 },
  { n: '全白', j: [.80, .80, .78], j2: [.70, .16, .08], p: [.50, .51, .53], h: [.82, .82, .80], lens: [.15, .15, .18], face: [.06, .06, .07], d: 4, y: .10, stripe: 0, brd: 1 }];
let FIT = OUTFITS[Math.floor(Math.random() * OUTFITS.length)];
const BOARDS = [[[.92, .62, .14], [.10, .10, .12]], [[.85, .86, .88], [.70, .12, .10]], [[.12, .36, .42], [.90, .84, .70]], [[.10, .10, .12], [.95, .45, .10]]];
const RPAL = [];
function setFit(i) { if (i !== undefined) FIT = OUTFITS[((i % OUTFITS.length) + OUTFITS.length) % OUTFITS.length]; const BRD = BOARDS[FIT.brd], hGloss = FIT.h[0] > .5 ? .5 : .28;   // 白头盔亮面，深色头盔哑光
  RPAL.length = 0; RPAL.push([...FIT.j, .11], [.045, .047, .052, .12], [...FIT.p, .02], [.05, .05, .055, .1], [.05, .05, .055, .3], [...FIT.face, .03],
    [...FIT.h, hGloss], [.03, .03, .035, .4], [...FIT.lens, 2.9], [.10, .10, .11, .2], [.03, .03, .035, .5], [...BRD[0], .6], [...BRD[1], .6], [.05, .05, .055, .3], [.16, .16, .18, .25], [.55, .56, .58, .9]);
  if (typeof rig !== 'undefined' && rig) rig.pal = null; }
setFit();
// 骨头：把静止姿势里的一个坐标框（原点 o，三轴 A）搬到摆好的姿势（原点 o2，三轴 A2）
function boneM(k, o, A, o2, A2) { const m = rig.M, b = k * 16;
  for (let c = 0; c < 3; c++) for (let r = 0; r < 3; r++) m[b + c * 4 + r] = A2[0][r] * A[0][c] + A2[1][r] * A[1][c] + A2[2][r] * A[2][c];
  for (let r = 0; r < 3; r++) m[b + 12 + r] = o2[r] - (m[b + r] * o[0] + m[b + 4 + r] * o[1] + m[b + 8 + r] * o[2]);
  m[b + 3] = m[b + 7] = m[b + 11] = 0; m[b + 15] = 1; }
const xf = (k, p) => { const m = rig.M, b = k * 16; return [0, 1, 2].map(r => m[b + r] * p[0] + m[b + 4 + r] * p[1] + m[b + 8 + r] * p[2] + m[b + 12 + r]); };
const frameOf = (d, pole) => { const x = norm(d), s = norm(cross(x, pole)); return [x, s, cross(s, x)]; };   // 骨头方向 + 弯曲方向
const RX = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
// 两段 IK：根 a，目标 t，长度 l1 l2，膝/肘朝 pole 那边弯
function ik(a, t, l1, l2, pole) { let d = sub(t, a), L = vlen(d); const dn = mul(d, 1 / (L || 1)); L = clamp(L, Math.abs(l1 - l2) + 1e-3, l1 + l2 - 1e-3);
  const x = (l1 * l1 - l2 * l2 + L * L) / (2 * L), h = Math.sqrt(Math.max(0, l1 * l1 - x * x)), pn = norm(sub(pole, mul(dn, dot(pole, dn))));
  return [add(a, add(mul(dn, x), mul(pn, h))), add(a, mul(dn, L))]; }
function limbBones(kA, kB, rA, rB, rC, a2, mid2, end2, restPole, pole2) {   // 上段、下段两根骨头
  boneM(kA, rA, frameOf(sub(rB, rA), restPole), a2, frameOf(sub(mid2, a2), pole2));
  boneM(kB, rB, frameOf(sub(rC, rB), restPole), mid2, frameOf(sub(end2, mid2), pole2)); }
let poseDt = 1 / 60;
function drawRider() {
  // 姿势的平滑按真实时间算（以前是每画一帧走固定比例：25 帧的机器上人反应慢一倍多，144 帧的屏上又太快）
  const ease = f => 1 - Math.pow(1 - f, poseDt * 60);
  // 空中：小跳时板跟着脚下的坡面（真人会让板平行于要落的坡），离地 1.5 米以上才慢慢放平
  const nT = nAt(R.x, R.z), hAir = R.air ? R.y - hAt(R.x, R.z) : 0, kLv = clamp((hAir - 1.5) / 3, 0, 1);
  const n = R.air ? norm([nT[0] * (1 - kLv), nT[1] * (1 - kLv) + kLv, nT[2] * (1 - kLv)]) : nT, dh = [Math.sin(R.th), 0, Math.cos(R.th)];
  const F = norm(sub(dh, mul(n, dot(dh, n)))), Rt0 = norm(cross(F, n)), sp = vlen(R.v);
  const eAbs = Math.abs(R.edge || 0); R.lean += ((R.air ? 0 : (R.sw ? -1 : 1) * Math.max(Math.atan(Math.min(.6, sp * eAbs * .09)) * clamp(sp / 6, 0, 1), .42 * Math.min(1, eAbs / .8) * clamp(sp / 2.5, 0, 1)) * Math.sign(R.edge || 0)) - R.lean) * ease(.12);   // 按住转弯：慢的时候离心力小，但人照样会把身子倒进弯里、膝盖往雪上压（看得出在立刃）   // 压刃：身体倒向弯心，倒多少由离心力决定   // 刻滑：速度越快压得越低
  const fallT = R.fall > 0 ? Math.min(1, R.fall * 2) : 0; R.landK = (R.landK || 0) * (1 - ease(.1));
  // 没有操作时人也不是雕像：几秒一次的重心前后移、膝盖轻轻屈伸、头左右看、手微微晃（几个不成倍数的慢正弦叠起来，不会循环得很明显）
  const calm = (R.air ? 0 : 1) * (1 - clamp(Math.abs(R.steer || 0) * 2, 0, 1)) * (1 - R.brake), T = time;
  const idA = calm * (.035 * Math.sin(T * .37) + .02 * Math.sin(T * .91 + 1.3)), idC = calm * (.05 * Math.sin(T * .53 + .4) + .025 * Math.sin(T * 1.31)), idH = calm * (.28 * Math.sin(T * .23 + 2) + .12 * Math.sin(T * .71));
  // Ollie 分几拍：蓄力下蹲 → 起跳瞬间腿蹬直 → 空中收腿（把板提到身下）→ 快落地时腿伸出去找雪 → 落地屈膝缓冲（landK）
  // 「快落地」要看相对坡面的下落速度：以前用的是世界坐标的竖直速度，在坡上一起跳就已经是负的，于是永远在"伸腿找雪"、从来不收腿
  const aT = R.air ? R.airT || 0 : 0, vy = R.air ? dot(R.v, nT) : 0;
  const pop = R.air && R.popped ? 1 - sstep(.05, .16, aT) : 0, reach = R.air ? clamp((-vy - 1.2) / 2.2, 0, 1) * sstep(.02, .3, aT) : 0, tuckA = R.air ? sstep(.06, .24, aT) * (1 - reach) : 0;
  const Rt = norm(add(mul(Rt0, Math.cos(R.lean)), mul(n, -Math.sin(R.lean)))), U0 = norm(cross(Rt, F));
  // 刹车：板横过来搓雪，人要往山上那边倒、靠在刃上顶住减速的力（以前人是笔直站在横着的板上，像站在平地）。
  // 刹哪一边在开始刹的那一刻定下来（正在右拐就用脚尖刃，否则用脚跟刃、脸朝下山），中途不换边
  const bkA = Math.max(R.brake, R.ab || 0), swS = R.sw ? -1 : 1;
  if (bkA < .06 || !R.bside) R.bside = (R.steer || 0) * swS > .25 ? 1 : -1;
  const bkT = bkA * .36 * clamp(sp / 4, .25, 1) * (R.air ? 0 : 1), U = norm(sub(U0, mul(F, swS * Math.tan(bkT))));
  const c = clamp(.47 + idC + R.tuck * .3 + R.brake * .15 + (R.air ? .12 + .25 * tuckA - .45 * pop - .15 * reach + R.grab * .5 : 0) + R.charge * .45 + .22 * Math.min(1, eAbs / .8) * (R.air ? 0 : 1) + clamp(sp / 80, 0, .08) + fallT * .5 + R.landK * .55 - .05 * clamp(R.lean * 2.2, 0, 1), 0, 1); R.crouch += (c - R.crouch) * ease(pop > 0 || R.landK > .3 ? .45 : .18);   // 真人照片里大多是"微蹲"：膝盖弯、胯在脚上方，不是深蹲
  const cr = R.crouch, base = [R.x, R.y, R.z], breath = Math.sin(time * 2.2) * .004;
  const sk = bkA * 1.1 * R.bside * swS, bF0 = add(mul(F, Math.cos(sk)), mul(Rt, Math.sin(sk))), bF = norm(sub(bF0, mul(U, dot(bF0, U)))), bR = norm(cross(bF, U));
  // 身体坐标：a 沿板（+ 是板头，左脚），y 向上，t 朝脚尖（胸口朝向）
  const B = (a, y, t) => add(base, add(add(mul(bF, a), mul(U, y)), mul(bR, t)));
  const V3 = (a, y, t) => add(add(mul(bF, a), mul(U, y)), mul(bR, t));
  if (!rig) return; rig.on = true; riderColors(RPAL);
  // Ollie 的板：起跳那一下后脚踩板尾、前脚先提起来，板头翘起约 22°，升到最高点前后脚跟上把板拉平（以前板一直是平的，像被人整块端起来）
  const lead = swS, pit = R.air && R.popped ? .40 * sstep(0, .07, aT) * (1 - sstep(.13, .38, aT)) * lead : 0;
  const pF = norm(add(mul(bF, Math.cos(pit)), mul(U, Math.sin(pit)))), pU = norm(sub(mul(U, Math.cos(pit)), mul(bF, Math.sin(pit))));
  const pBase = add(base, mul(sub(bF, pF), -.27 * lead));                         // 绕着后脚转：后脚的位置不动
  const BB = (a, y, t) => add(pBase, add(add(mul(pF, a), mul(pU, y)), mul(bR, t)));   // 板和两只脚用翘起来的这套坐标，身体还是用原来的
  boneM(17, [0, 0, 0], RX, pBase, [pF, pU, bR]);                                  // 板：板自己的坐标直接搬到板的位置
  const J = rig.J, j = k => J[k];
  // 身体朝向：人的 +X（左手边）→ 板头，+Z（胸口）→ 脚尖那边。carve 时屁股往弯里沉
  const edge = clamp(R.lean * 2.2, -1, 1);                                     // >0 往脚尖那边压
  const twH = .14 + .08 * R.tuck, twC = .28 + .1 * R.tuck - .08 * R.grab;   // 肩膀基本跟板平行，只往板头微微打开           // 胯、肩膀向板头打开
  const hipH = lerp(.95, .64, cr) - .08 * Math.max(0, -edge) + .03 * Math.max(0, edge) - (R.air ? .32 * R.grab + .14 * tuckA : 0) + breath, pelT = -.03 - .04 * cr - .05 * Math.max(0, -edge) + .08 * Math.max(0, edge);   // 后刃：屁股往脚跟那边、往下坐；前刃：胯往脚尖顶   // 平时膝盖只弯 40° 左右（照片里的人站得挺高），蹲多少看 cr；空中抓板时是把板收到身下，不是人蹲到板上       // 骨盆离板高度、前后
  const rot = (tw, fwd) => { const z = norm(V3(Math.sin(tw), 0, Math.cos(tw))), x = norm(V3(Math.cos(tw), 0, -Math.sin(tw))); // 绕 U 转 tw，再往前弯 fwd
    const y = norm(add(mul(U, Math.cos(fwd)), mul(z, Math.sin(fwd)))); return [x, y, cross(x, y)]; };
  const bendH = .05 + .13 * cr + .06 * R.tuck + .05 * Math.max(0, -edge) - .12 * Math.max(0, edge), bendC = .01 + .04 * cr + .08 * R.tuck - .06 * Math.max(0, edge) + .75 * R.grab;   // 挺胸：压刃时胸口抬着、背是直的，弯的是膝盖和胯   // 上身基本直：弯在膝盖和胯，不是驼背。后刃坐下去时上身往脚尖那边探来配重，前刃上身更直
  const Ap = rot(twH, bendH), Ac = rot(twC, bendH + bendC), An = rot(twC + .3, bendH + bendC * .3);
  const pelvO = B(.02 * cr + idA, hipH, pelT);
  boneM(0, j('pelvis'), RX, pelvO, Ap);
  const Asp = rot((twH + twC) / 2, bendH + bendC * .5);
  boneM(1, j('spine'), RX, xf(0, j('spine')), Asp);
  boneM(2, j('chest'), RX, xf(1, j('chest')), Ac);
  boneM(3, j('neck'), RX, xf(2, j('neck')), An);
  // 头：看着板头前面的雪道
  const lk0 = norm(add(add(mul(bF, (R.sw ? -1 : 1) * .82 * Math.cos(idH)), mul(bR, .35 + .5 * Math.sin(idH))), mul(U, -.07 - .04 * cr))), look = lk0, hx = norm(cross(U, look)), hy = cross(look, hx);
  boneM(4, j('head'), RX, xf(3, j('head')), [hx, hy, look].map((v, i) => i === 0 ? v : v));
  // 腿：脚在固定器上（前脚 +15°，后脚 -6°），膝盖朝脚尖 + 往板头那边
  const legs = [['L', 0.27, .26, 11, 13, 15], ['R', -.27, -.10, 12, 14, 16]];
  for (const [s, fa, ang, kT, kS, kF] of legs) {
    const hip = xf(0, j('hip.' + s)), ank = BB(fa, .162, .0);
    const l1 = vlen(sub(j('kn.' + s), j('hip.' + s))), l2 = vlen(sub(j('an.' + s), j('kn.' + s)));
    const pole = norm(add(add(mul(bR, 1), mul(bF, s === 'L' ? .10 : .14)), mul(U, .15)));   // 前膝朝脚尖，后膝往前膝那边扣一点（照片里的单板站姿，不是罗圈腿）   // 膝盖朝脚尖、各自在脚的正上方，不内扣
    const [kn, an] = ik(hip, ank, l1, l2, pole);
    limbBones(kT, kS, j('hip.' + s), j('kn.' + s), j('an.' + s), hip, kn, an, [0, 0, 1], pole);
    const toe = norm(add(mul(bR, Math.cos(ang)), mul(pF, Math.sin(ang)))), fx = norm(cross(pU, toe));
    boneM(kF, j('an.' + s), RX, an, [fx, pU, toe]);
  }
  // 手：前手（左）伸向板头保持平衡，后手（右）在后脚上方；抓板时后手去抓脚尖那边（Indy）或板尾（Tail）
  const tail = key('KeyS', 'ArrowDown'), g = R.grab, arm = clamp(.1 + .45 * Math.abs(edge) + .15 * R.tuck + (R.air ? .35 : 0), 0, 1), ae = Math.abs(edge);
  const sway = Math.sin(time * 1.3) * .012 + calm * .02 * Math.sin(time * .61 + 1), he = Math.max(0, -edge), te = Math.max(0, edge), air = R.air ? 1 : 0;
  // 照片里的手：放松垂在身前，手肘微弯贴着身体，手在胯的高度；前手在前膝上方略往前，后手在后胯旁边。
  // 后刃（坐下去）两手往前伸到脚尖那边配重；前刃前手往板头指、后手在后膝上方；空中两手张开一点保持平衡
  // 压刃越狠两手张得越开：前手伸向板头、抬到腰上，后手往板尾那边打开，像走钢丝一样配平；起跳那一下两手往上带
  // 试滑时看到的毛病：后刃两臂平举到肩膀高、像飞机翅膀。真人后刃是往下坐，两手在腰的高度往脚尖那边探出去配重，不会举那么高
  const spd = clamp(sp / 18, 0, 1) * (1 - air);
  const handT = { L: B(.30 + .10 * he + .10 * te + .15 * ae + .22 * air + .05 * spd, hipH - .04 + .06 * arm + .02 * he + .06 * ae + .20 * air + .12 * pop + sway, .17 + .22 * he + .02 * te + .06 * air + .03 * spd),
                  R: B(-.20 - .02 * te - .15 * ae - .20 * air - .05 * spd, hipH - .08 + .05 * arm + .01 * he + .05 * ae + .16 * air + .10 * pop - sway, .12 + .18 * he + .02 * te + .02 * air + .03 * spd) };
  handT.R = handT.R.map((v, i) => lerp(v, (tail ? B(-.60, .14, .0) : B(-.05, .14, .15))[i], g));
  for (const [s, kU, kF, kH] of [['L', 5, 7, 9], ['R', 6, 8, 10]]) {
    const sh = xf(2, j('sh.' + s)), l1 = vlen(sub(j('el.' + s), j('sh.' + s))), l2 = vlen(sub(j('wr.' + s), j('el.' + s)));
    const pole = norm(add(add(mul(U, -.8), mul(Ac[2], -.45)), mul(Ac[0], s === 'L' ? .22 : -.22)));   // 手肘往下、往后，贴着身体，只微微向外
    const [el, wr] = ik(sh, handT[s], l1, l2, pole);
    const rp = [0, 0, -1];                                                     // 静止时手肘朝后
    limbBones(kU, kF, j('sh.' + s), j('el.' + s), j('wr.' + s), sh, el, wr, rp, pole);
    rig.M.copyWithin(kH * 16, kF * 16, kF * 16 + 16);                         // 手跟着前臂转
  }
}

// ───────────────────────── 声音：全部现算 ─────────────────────────
let AC = null, wind, windF, carve, pad, noiseBuf;
function audio() {
  if (AC) return; try { AC = new (window.AudioContext || window.webkitAudioContext)(); } catch (e) { return; }
  const nb = AC.createBuffer(1, AC.sampleRate * 2, AC.sampleRate), d = nb.getChannelData(0); let b = 0;
  for (let i = 0; i < d.length; i++) { const w = Math.random() * 2 - 1; b = b * .98 + w * .02; d[i] = b * 6 + w * .15; } noiseBuf = nb;
  const src = () => { const s = AC.createBufferSource(); s.buffer = nb; s.loop = true; s.start(); return s; };
  windF = AC.createBiquadFilter(); windF.type = 'lowpass'; windF.frequency.value = 300; wind = AC.createGain(); wind.gain.value = 0; src().connect(windF).connect(wind).connect(AC.destination);
  const cf = AC.createBiquadFilter(); cf.type = 'bandpass'; cf.frequency.value = 2600; cf.Q.value = .7; carve = AC.createGain(); carve.gain.value = 0; src().connect(cf).connect(carve).connect(AC.destination);
  rumbleF = AC.createBiquadFilter(); rumbleF.type = 'lowpass'; rumbleF.frequency.value = 400; rumble = AC.createGain(); rumble.gain.value = 0; src().connect(rumbleF).connect(rumble).connect(AC.destination);
  const wf = AC.createBiquadFilter(); wf.type = 'bandpass'; wf.frequency.value = 1700; wf.Q.value = 9; whistle = AC.createGain(); whistle.gain.value = 0; src().connect(wf).connect(whistle).connect(AC.destination);
  pad = AC.createGain(); pad.gain.value = .0; const lp = AC.createBiquadFilter(); lp.type = 'lowpass'; lp.frequency.value = 700; pad.connect(lp).connect(AC.destination);
  [146.83, 220, 277.18, 329.63, 440].forEach((f, i) => { const o = AC.createOscillator(); o.type = i % 2 ? 'sine' : 'triangle'; o.frequency.value = f * (1 + (i - 2) * .0015); const g = AC.createGain(); g.gain.value = .22;
    const l = AC.createOscillator(); l.frequency.value = .05 + i * .023; const lg = AC.createGain(); lg.gain.value = .2; l.connect(lg).connect(g.gain); l.start(); o.connect(g).connect(pad); o.start(); });
  pad.gain.linearRampToValueAtTime(music.on ? .035 : 0, AC.currentTime + 6);
}
let rumble, rumbleF, whistle;
function thump(k) { if (!AC || k < .05) return; const t = AC.currentTime, n = AC.createBufferSource(); n.buffer = noiseBuf; const f = AC.createBiquadFilter(); f.type = 'lowpass'; f.frequency.value = 220; const g = AC.createGain();
  g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(.5 * k, t + .01); g.gain.exponentialRampToValueAtTime(.001, t + .35); n.connect(f).connect(g).connect(AC.destination); n.start(t); n.stop(t + .4); }
// —— 音乐：现场生成的环境音乐。时辰决定音阶和疏密：早上明亮、正午稀、黄昏转小调、夜里低而慢。N 键开关 ——
const music = { on: true, next: 0, bus: null, step: 0 };
try { if (localStorage.getItem('rusutsu.music') === '0') music.on = false; } catch (e) {}
function musicBus() { if (music.bus) return music.bus;
  const out = AC.createGain(); out.gain.value = music.on ? 1 : 0; const lp = AC.createBiquadFilter(); lp.type = 'lowpass'; lp.frequency.value = 2400;
  const dl = AC.createDelay(2); dl.delayTime.value = .43; const fb = AC.createGain(); fb.gain.value = .42; const wet = AC.createGain(); wet.gain.value = .5;
  out.connect(lp); lp.connect(AC.destination); lp.connect(dl); dl.connect(fb).connect(dl); dl.connect(wet).connect(AC.destination);
  return music.bus = out; }
function setMusic(on) { music.on = on; try { localStorage.setItem('rusutsu.music', on ? '1' : '0'); } catch (e) {} if (music.bus) music.bus.gain.setTargetAtTime(on ? 1 : 0, AC.currentTime, .4);
  if (pad) pad.gain.setTargetAtTime(on ? .035 : 0, AC.currentTime, .5); const b = $('p-mus'); if (b) b.textContent = '音乐：' + (on ? '开' : '关'); trick('音乐：' + (on ? '开' : '关'), 1.2); }
function note(f, t, dur, vol, bright) { const o = AC.createOscillator(), o2 = AC.createOscillator(), g = AC.createGain(); o.type = 'sine'; o2.type = 'triangle';
  o.frequency.value = f; o2.frequency.value = f * 2.001; const g2 = AC.createGain(); g2.gain.value = .18 * bright;
  g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(vol, t + .04 + .3 * (1 - bright)); g.gain.exponentialRampToValueAtTime(.0005, t + dur);
  o.connect(g); o2.connect(g2).connect(g); g.connect(musicBus()); o.start(t); o2.start(t); o.stop(t + dur + .1); o2.stop(t + dur + .1); }
function musicTick() { if (!music.on || R.mode === 'title' && !AC) return; const t = AC.currentTime; if (t < music.next) return;
  const c = env.clock, nt = env.night, dusk = sstep(14.5, 16.3, c) * (1 - nt);
  const root = 146.83 * (nt > .5 ? .75 : 1);                                        // D，夜里降到 A
  const major = [0, 2, 4, 7, 9, 12, 14, 16], minor = [0, 3, 5, 7, 10, 12, 15, 17], sc = (dusk > .5 || nt > .5) ? minor : major;
  const busy = nt > .5 ? .35 : c < 10 ? .8 : c < 14 ? .5 : .65, bright = nt > .5 ? .2 : .6 + .4 * (1 - dusk);
  music.step++; const deg = sc[Math.floor(Math.abs(Math.sin(music.step * 1.7 + c)) * sc.length) % sc.length];
  note(root * 2 * 2 ** (deg / 12), t + .02, 3.5 + 3 * (1 - busy), .05 * (.6 + .4 * Math.random()), bright);
  if (music.step % 4 === 0) note(root * 2 ** (sc[Math.floor(Math.random() * 3)] / 12) / 2, t + .02, 7, .05, .1);   // 低音
  if (Math.random() < busy * .5) note(root * 4 * 2 ** (sc[Math.floor(Math.random() * sc.length)] / 12), t + .25 + Math.random() * .4, 2.5, .025, bright);
  music.next = t + (1.2 + 2.2 * (1 - busy)) * (.7 + .6 * Math.random()); }
function audioTick(sp, slip) { if (!AC) return; musicTick(); const t = AC.currentTime, ground = R.air || R.mode !== 'ski' ? 0 : 1, gust = .75 + .25 * Math.sin(time * .7) * Math.sin(time * .31 + 1);
  wind.gain.setTargetAtTime(clamp(.03 + (sp / 26) ** 1.6 * .5, 0, 1.1) * .35 * gust, t, .2); windF.frequency.setTargetAtTime(220 + sp * 55, t, .2);     // 风声随速度涨
  whistle.gain.setTargetAtTime(clamp((sp - 16) / 40, 0, .5) * .05 * gust, t, .3);
  const pw = R.mode === 'ski' && pisteD[clamp(Math.round((R.x - DET.x0) / CELL), 0, NX - 1) + clamp(Math.round((R.z - DET.z0) / CELL), 0, NZ - 1) * NX] > 2;
  rumble.gain.setTargetAtTime(clamp(sp / 22, 0, 1) * (pw ? .16 : .24) * ground, t, .08); rumbleF.frequency.setTargetAtTime((pw ? 260 : 520) + sp * 14, t, .2);   // 板压雪：压雪道清脆，粉雪闷
  carve.gain.setTargetAtTime(clamp(slip * .03, 0, .25) * ground, t, .08); }

// ───────────────────────── 画一帧 ─────────────────────────
let camPos = null, camTgt = [0, 0, 0], fov = 1.05, time = 0;
function common(pr, cam) {
  gl.useProgram(pr.p); const u = pr.u;
  gl.uniform3fv(u.uSun, env.sun); gl.uniform3fv(u.uSunCol, env.sunCol); gl.uniform3fv(u.uZen, env.zen); gl.uniform3fv(u.uHor, env.hor); gl.uniform3fv(u.uAmb, env.amb); gl.uniform3fv(u.uCam, cam);
  gl.uniform1f(u.uNight, env.night); gl.uniform1f(u.uTime, time); gl.uniform1f(u.uFogK, env.fog); gl.uniform1f(u.uExp, env.exp); if (u.uPetal) gl.uniform1f(u.uPetal, env.petal);
  if (u.uRect) gl.uniform4fv(u.uRect, RECT); if (u.uShade) gl.uniform1i(u.uShade, 1); if (u.uMask) gl.uniform1i(u.uMask, 0); if (u.uSh) gl.uniform1i(u.uSh, 2);
  if (u.uLamp) gl.uniform1i(u.uLamp, 7); if (u.uLights) gl.uniform1f(u.uLights, env.lights); if (u.uTreeD) gl.uniform1f(u.uTreeD, Q.treeD);
  return u;
}
let shM = null;
function drawTrees(pr, vp, cam, planes, maxD, lod, hiD) {
  const u = common(pr, cam); gl.uniformMatrix4fv(u.uVP, false, vp); gl.uniform2f(u.uLod, lod[0], lod[1]); gl.uniform1f(u.uNear, planes ? 1 : 0);
  if (u.uFoc) gl.uniform4f(u.uFoc, R.x, R.y + 1, R.z, planes && R.mode === 'ski' && camMode !== 3 && !photo.on ? 1 : 0);
  if (u.uShM) { gl.uniformMatrix4fv(u.uShM, false, shM); gl.uniform1f(u.uShR, SHR); }
  // 近处用细的云杉，远处用粗的：按块切换
  const passes = [[birMesh, 'bb', 'nb', 0, 1e9], [sakMesh, 'bs', 'ns', 0, 1e9]];
  for (let v = 0; v < FIRV; v++) passes.push([conMesh[v], v, 0, hiD], [conLo[v], v, hiD, Math.max(hiD, 520)], [conFar[v], v, Math.max(hiD, 520), 1e9]);
  for (const pass of passes) {
    gl.bindVertexArray(pass[0].vao); const fv = typeof pass[1] === 'number';
    for (const c of treeChunks) {
      const B = fv ? c.bcv && c.bcv[pass[1]] : c[pass[1]]; if (!B) continue;
      const cd = Math.hypot(c.cx - cam[0], c.cz - cam[2]); if (cd > maxD + c.rad) continue;
      if (fv ? cd < pass[2] || cd >= pass[3] : cd < pass[3] || cd >= pass[4]) continue;
      if (planes && !visible(planes, c.cx, c.cy, c.cz, c.rad)) continue;
      gl.bindBuffer(gl.ARRAY_BUFFER, B); gl.vertexAttribPointer(3, 4, gl.FLOAT, false, 20, 0); gl.vertexAttribPointer(4, 1, gl.FLOAT, false, 20, 16);
      gl.drawArraysInstanced(gl.TRIANGLES, 0, pass[0].n, fv ? c.ncv[pass[1]] : c[pass[2]]);
    }
  }
}
const SEA_Y = 520;
// 画质三档：分辨率、近处细树的范围、树画多远、阴影范围、光束、花瓣数
const QUAL = [{ name: '低', dpr: 1, hiD: 90, treeD: 900, shR: 200, rays: 0, petal: .2 },
  { name: '中', dpr: 1.5, hiD: 140, treeD: 1150, shR: 270, rays: 1, petal: .35 },
  { name: '高', dpr: 2, hiD: 210, treeD: 1400, shR: 340, rays: 1, petal: .45 }];
let qi = 2; try { const v = +localStorage.getItem('rusutsu.q'); if (v >= 0 && v <= 2 && localStorage.getItem('rusutsu.q') !== null) qi = v; } catch (e) {}
let Q = QUAL[qi], SHR = Q.shR, qPicked = false, perf = { t: 0, n: 0 };
function setQualQuiet(i) { qi = i; Q = QUAL[i]; SHR = Q.shR; const b = $('p-q'); if (b) b.textContent = '画质：' + Q.name; }
function setQual(i, auto) { qi = i; Q = QUAL[i]; SHR = Q.shR; if (!auto) { qPicked = true; try { localStorage.setItem('rusutsu.q', i); } catch (e) {} }
  cue('画质：' + Q.name + (auto ? '（帧率太低，自动降了一档，Q 可以改回）' : '')); cueT = 2.5; const b = $('p-q'); if (b) b.textContent = '画质：' + Q.name; }
// 手机屏幕像素密度是 3 倍左右：以前最高只画到 2 倍、掉帧时降到 60%、低画质只有 1 倍，放大以后发糊。
// 手机上改成：分辨率跟着屏幕走（高 3 倍 / 中 2.5 倍 / 低 2 倍），掉帧最多降到 80%，再不行降的是树、阴影这些细节，不是清晰度
const MOB = matchMedia('(pointer: coarse)').matches, RSMIN = MOB ? .8 : .6, capDpr = () => MOB ? [2, 2.5, 3][qi] : Q.dpr;
const YOTEI = [-8430, -10640];   // 羊蹄山顶在本地坐标里的位置（x 向东、z 向南）
function frame(now, man) {   // man：测试脚本直接调（__ski.step），不靠浏览器的动画回调（窗口在后台时回调会停）
  if (man !== true) requestAnimationFrame(frame);
  const T = self.__ski; if (man !== true && T && T.gate !== undefined) { if (T.gate <= 0) return; T.gate--; }
  const dt = T && T.fixed ? T.fixed : Math.min(.05, (now - (frame.t || now)) / 1000); frame.t = now; if (!paused) time += dt;   // fixed：测试脚本用固定步长逐帧回放
  if (T && T.pre && !paused) T.pre(dt);
  // 动态分辨率：按最近的帧时间在 60%~100% 之间连续调，掉帧先降分辨率，再不行才降画质档
  if (!paused && dt > 0 && !perf.lock) { perf.ft = perf.ft ? perf.ft * .95 + dt * .05 : dt; if (perf.ft > 1 / 40) perf.rs = Math.max(RSMIN, (perf.rs || 1) - dt * .25); else if (perf.ft < 1 / 57) perf.rs = Math.min(1, (perf.rs || 1) + dt * .08); }
  const dpr = Math.min(devicePixelRatio || 1, capDpr()) * Math.round((perf.rs || 1) * 10) / 10, w = Math.round(innerWidth * dpr), h = Math.round(innerHeight * dpr);
  if (cv.width !== w || cv.height !== h) { cv.width = w; cv.height = h; }

  // —— 时间往前走：白天 20 秒一小时，夜里 9 秒一小时，一整天大约五分半钟；帧率监测 ——
  if (!paused && env.flow && R.mode !== 'title') { const el = sunAt(env.clock).el; env.clock += dt / (el > -4 ? 20 : 9); if (env.clock >= 24) { env.clock -= 24; env.days = (env.days || 0) + 1; }
    frame.envT = (frame.envT || 0) + dt; if (frame.envT > .25) { frame.envT = 0; setEnv(false); } }
  bakeStep(12); skyTick(dt);
  if (!paused && R.mode === 'ski' && !qPicked && qi > 0 && !perf.lock) { perf.t += dt; perf.n++; if (perf.t > 5) { if (perf.t / perf.n > 1 / 36 && (perf.rs || 1) <= RSMIN + .02) setQual(qi - 1, true); perf.t = perf.n = 0; } }
  if (cueT > 0) { cueT -= dt; if (cueT <= 0) { cueT = 0; cue(''); } }   // 提示到时间就收起来，不一直挂着

  // —— 更新 ——
  let slip = 0;
  if (!paused) {
    if (mouseMode) steerMark();
    if (R.mode === 'ski') { const n = Math.max(1, Math.ceil(dt / (1 / 120))); for (let i = 0; i < n; i++) stepRider(dt / n); slip = Math.abs(R.steer) * vlen(R.v) * .25 + R.brake * vlen(R.v) * .4; }
    else if (R.mode === 'lift') { R.ls += dt * 17; if (R.ls >= R.lift.len) leaveLift(); }
    for (let i = parts.length - 1; i >= 0; i--) { const p = parts[i]; p.life -= dt * p.k; if (p.life <= 0) { parts[i] = parts[parts.length - 1]; parts.pop(); continue; } p.v[1] -= p.g * dt; p.v = mul(p.v, 1 - dt * 2.2); p.v[0] += .6 * dt; p.p = add(p.p, mul(p.v, dt)); const g = hAt(p.p[0], p.p[2]); if (p.p[1] < g) { p.p[1] = g; p.v[1] = 0; } }
  }
  const sp = R.mode === 'ski' ? vlen(R.v) : 0; audioTick(R.mode === 'lift' ? 14 : sp, slip);

  // —— 镜头 ——
  let eye, tgt;
  if (R.mode === 'title') {                         // 站在山顶，朝太阳那边慢慢摇镜：逆光、云海、远山
    // 封面：从伊索拉山顶望向西北 16 公里外的羊蹄山（真实方位：北纬 42.8267、东经 140.8114，海拔 1898 米），镜头在它左右慢慢摇
    const c = [760, 0, 2250], ya = Math.atan2(YOTEI[0] - c[0], YOTEI[1] - c[2]), ar = innerWidth / Math.max(1, innerHeight),
      a = ya + .10 * clamp((ar - .8) / .5, 0, 1) + Math.sin(time * .045) * .16 * clamp(ar / 1.33, .25, 1);   // 手机竖屏画面窄：山放正中、少摇一点、视角放宽，整座山都在画面里
    eye = [c[0] - Math.sin(a) * 260, 0, c[2] - Math.cos(a) * 260]; eye[1] = Math.max(hAt(eye[0], eye[2]) + 70, 1060);
    tgt = [eye[0] + Math.sin(a) * 1000, eye[1] - 28, eye[2] + Math.cos(a) * 1000]; fov = .72 / clamp(ar, .55, 1); }
  else if (R.mode === 'lift') { const p = R.lift.at(R.ls), d = R.lift.dir, yaw = Math.atan2(d[0], d[1]) + lookYaw, pt = -.12 + lookPitch; eye = [p[0], p[1] - 2.6, p[2]]; tgt = add(eye, [Math.sin(yaw) * Math.cos(pt), Math.sin(pt), Math.cos(yaw) * Math.cos(pt)]); fov = 1.08; camPos = null; }
  else {
    const vh = Math.hypot(R.v[0], R.v[2]); let hd = vh > 3 ? Math.atan2(R.v[0], R.v[2]) : travelTh();
    if (ctl.on && ctl.aim === ctl.aim && !R.air) hd += wrapA(ctl.aim - hd) * .75;   // 拖动时镜头立刻看向想去的方向，人随后拐过去
    frame.hd = frame.hd === undefined || !camPos ? hd : frame.hd + wrapA(hd - frame.hd) * Math.min(1, dt * (ctl.on ? 6 : 3.5));
    const yaw = frame.hd + lookYaw, cm = camMode, dist = [4.3 + sp * .03, 4.3, 7.8, .01][cm], hgt = [.55, 1.65, 3.2, 0][cm];   // 追随视角近一点、低一点：人占画面约四分之一高
    const head = [R.x, R.y + 1.45, R.z];
    if (cm === 3) { eye = add(head, [0, .1, 0]); const pt = -.16 + lookPitch; tgt = add(eye, [Math.sin(yaw) * Math.cos(pt), Math.sin(pt) + Math.min(0, R.v[1] / (sp + 5)) * .6, Math.cos(yaw) * Math.cos(pt)]); }
    else if (cm === 0) {                            // 电影视角：贴着雪面的低机位、广角，从侧后方往上看人和天空；腾空时绕到前面回望
      R.camAir = clamp((R.camAir || 0) + (R.air && R.airT > .25 ? dt * 1.2 : -dt * .8), 0, 1); const ca = sstep(0, 1, R.camAir);
      const sy = Math.atan2(env.sun[0], env.sun[2]), day = env.night < .5 && env.sun[1] > 0;      // 腾空时镜头绕到人和太阳的连线上，人逆光飞进天空里
      let tgtA = day ? sy : yaw + 2.3; tgtA = yaw + Math.atan2(Math.sin(tgtA - yaw), Math.cos(tgtA - yaw));
      const cy = yaw + .55 * (Math.sin(time * .07) > 0 ? 1 : -1) * .35 * (1 - ca) + (tgtA - yaw) * ca;
      const want = [0, 0, 0];
      want[0] = R.x - Math.sin(cy) * dist * (1 + ca * .6); want[2] = R.z - Math.cos(cy) * dist * (1 + ca * .6);
      const gw = hAt(want[0], want[2]); want[1] = Math.max(gw + hgt + lookPitch * 4, Math.min(R.y + .5, gw + 3)) + ca * .3;   // 人跳起来镜头不跟着往上，人就飞进天空里
      camPos = camPos ? camPos.map((v, i) => v + (want[i] - v) * Math.min(1, dt * (i === 1 ? 5 : 4 - ca * 2))) : want;
      const g = hAt(camPos[0], camPos[2]) + .35; if (camPos[1] < g) camPos[1] = g;
      camPush(camPos); { const g2 = hAt(camPos[0], camPos[2]) + .35; if (camPos[1] < g2) camPos[1] = g2; }
      eye = camPos; tgt = add([R.x, R.y + 1.0 + .3 * ca, R.z], [Math.sin(yaw) * 2.5 * (1 - ca), .25, Math.cos(yaw) * 2.5 * (1 - ca)]);
    }
    else {
      R.camAir = clamp((R.camAir || 0) + (cm === 1 && R.air && R.airT > .35 ? dt * 1.1 : -dt * 1.2), 0, 1); const ca = sstep(0, 1, R.camAir);   // 追随视角：大跳时也绕到逆光那边拍一下，落地前回到身后
      const sy = Math.atan2(env.sun[0], env.sun[2]), day = env.night < .5 && env.sun[1] > 0; let tA = day ? sy : yaw + 2.3; tA = yaw + Math.atan2(Math.sin(tA - yaw), Math.cos(tA - yaw));
      const cy = yaw + (tA - yaw) * ca * .8 + .26 * (1 - ca), dd = dist * (1 + ca * .4);   // 稍微偏到侧后方：两条腿分得开，看得出板子的刃
      // 快的时候视野变广（看得出速度），同时镜头按比例靠近，人在画面里一直一样大（不会越快越小）
      const fz = Math.tan(.47) / Math.tan(fov / 2), dz = dd * fz;
      // 跳起来时镜头高度跟着地面走、不跟人往上：小 ollie 也看得出离地；大跳（地面落得很远）时最多让人比镜头参考高 2.5 米
      const gy = hAt(R.x, R.z), refY = R.air ? Math.max(gy, R.y - 2.5) : R.y;
      const off = [-Math.sin(cy) * dz, refY + hgt * (1 - ca * .6) + lookPitch * 6 - R.y, -Math.cos(cy) * dz];
      // 平滑的是「相对人的位置」，不是世界坐标：再快镜头也不会被甩在后面
      R.camOff = R.camOff && camPos ? R.camOff.map((v, i) => v + (off[i] - v) * Math.min(1, dt * (i === 1 ? 5 : 6 - ca * 3))) : off;
      const want = [R.x + R.camOff[0], R.y + R.camOff[1], R.z + R.camOff[2]];
      camPos = want.slice();
      if (sp > 8) { const k = Math.min(1, (sp - 8) / 12) * .012; camPos[0] += Math.sin(time * 37) * k; camPos[1] += Math.sin(time * 53 + 1) * k; }   // 快时一点点雪面震动
      const g = hAt(camPos[0], camPos[2]) + 1.1; if (camPos[1] < g) camPos[1] = g;
      camPush(camPos); { const g2 = hAt(camPos[0], camPos[2]) + 1.1; if (camPos[1] < g2) camPos[1] = g2; }
      const tH = R.air ? [R.x, Math.max(gy, R.y - 2.5) + 1.45 + (R.y - Math.max(gy, R.y - 2.5)) * .45, R.z] : head;   // 看向的点也只跟一半高度：人在画面里往上跳
      eye = camPos; tgt = add(tH, [Math.sin(yaw) * 3.2 * (1 - ca), -.5 * (1 - ca), Math.cos(yaw) * 3.2 * (1 - ca)]);
    }
    fov += ((camMode === 0 ? 1.22 : .94) + clamp(sp / 45, 0, 1) * .26 - fov) * Math.min(1, dt * 3);
  }
  if (photo.on) {                                   // 自由镜头：WASD 走，E/C 上下，Shift 快，鼠标拖动看，滚轮变焦
    const fw = [Math.sin(photo.yaw), 0, Math.cos(photo.yaw)], rt = [Math.cos(photo.yaw), 0, -Math.sin(photo.yaw)], spd = (key('ShiftLeft', 'ShiftRight') ? 30 : 7) * dt;
    const mv = (k1, k2, v) => { if (key(k1, k2)) photo.pos = add(photo.pos, mul(v, spd)); };
    mv('KeyW', 'ArrowUp', fw); mv('KeyS', 'ArrowDown', mul(fw, -1)); mv('KeyD', 'ArrowRight', mul(rt, -1)); mv('KeyA', 'ArrowLeft', rt); mv('KeyE', 'PageUp', UP); mv('KeyC', 'PageDown', mul(UP, -1));
    const g = hAt(photo.pos[0], photo.pos[2]) + .4; if (photo.pos[1] < g) photo.pos[1] = g;
    eye = photo.pos; tgt = add(eye, [Math.sin(photo.yaw) * Math.cos(photo.pitch), Math.sin(photo.pitch), Math.cos(photo.yaw) * Math.cos(photo.pitch)]); fov = photo.fov;
  }
  lastEye = eye; lastTgt = tgt;
  if (!key('MouseLook')) { lookYaw *= 1 - Math.min(1, dt * 2.5); lookPitch *= 1 - Math.min(1, dt * 2.5); }
  const asp = w / h, view = lookAt(eye, tgt, UP), vp = mmul(persp(fov, asp, .4, 70000), view.m), planes = frustum(vp);

  // —— 拼这一帧的人、缆车 ——
  boxes.n = balls.n = 0; body.nv = body.ni = 0; if (rig) rig.on = false; drawLifts(eye, time); drawLamps(eye); drawPoles(eye);
  const nShadowCut = [boxes.n, balls.n];
  poseDt = clamp(dt, 1 / 240, .05); if (R.mode === 'ski' && (camMode !== 3 || photo.on)) drawRider();

  // —— 第一遍：从太阳的位置看，记下近处谁挡住了光（树影、人影） ——
  const sc = R.mode === 'title' ? tgt : add([R.x, R.y, R.z], mul(view.f, 110)), snap = 6;
  const ctr = [Math.round(sc[0] / snap) * snap, Math.round(sc[1] / snap) * snap, Math.round(sc[2] / snap) * snap];
  const lv = lookAt(add(ctr, mul(env.sun, 1600)), ctr, Math.abs(env.sun[1]) > .95 ? [1, 0, 0] : UP), lvp = mmul(ortho(SHR + 40, 10, 3200), lv.m);
  gl.bindFramebuffer(gl.FRAMEBUFFER, shFbo); gl.viewport(0, 0, SHN, SHN); gl.enable(gl.DEPTH_TEST); gl.depthMask(true); gl.clear(gl.DEPTH_BUFFER_BIT);
  gl.enable(gl.POLYGON_OFFSET_FILL); gl.polygonOffset(2, 4);
  shM = lvp; drawTrees(treeDepthP, lvp, ctr, null, SHR + 40, [1e8, 1e9], Math.min(160, Q.hiD));
  gl.useProgram(shapeDepthP.p); gl.uniformMatrix4fv(shapeDepthP.u.uVP, false, lvp); drawShapes(boxes); drawShapes(balls);
  gl.useProgram(bodyDepthP.p); gl.uniformMatrix4fv(bodyDepthP.u.uVP, false, lvp); bodyDraw();
  gl.useProgram(riderDepthP.p); gl.uniformMatrix4fv(riderDepthP.u.uVP, false, lvp); riderDraw(riderDepthP);
  gl.disable(gl.POLYGON_OFFSET_FILL); gl.bindFramebuffer(gl.FRAMEBUFFER, null);

  // —— 第二遍：正式画（有浮点缓冲就画进去，最后再显影） ——
  if (HDR) { postSize(w, h); gl.bindFramebuffer(gl.FRAMEBUFFER, post.ms); }
  gl.viewport(0, 0, w, h); gl.clearColor(0, 0, 0, 1); gl.enable(gl.DEPTH_TEST); gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT); gl.depthFunc(gl.LEQUAL); gl.disable(gl.BLEND);
  let u = common(terrainP, eye); gl.uniformMatrix4fv(u.uVP, false, vp); gl.uniformMatrix4fv(u.uShM, false, lvp); gl.uniform1f(u.uShR, SHR);
  const rOn = R.mode === 'ski' && !(camMode === 3 && !photo.on), rGap = R.air ? clamp(1 - (R.y - hAt(R.x, R.z)) / 4, 0, 1) : 1; gl.uniform4f(u.uRider, R.x, hAt(R.x, R.z), R.z, rOn ? (.28 + .3 * env.night) * rGap : 0);
  gl.uniform1f(u.uFar, 0); gl.bindVertexArray(detMesh.vao);
  for (const c of detMesh.chunks) if (visible(planes, c.x, c.y, c.z, c.rad)) gl.drawElements(gl.TRIANGLES, c.count, gl.UNSIGNED_INT, c.start * 4);
  gl.uniform1f(u.uFar, 1); gl.bindVertexArray(farMesh.vao);
  for (const c of farMesh.chunks) if (visible(planes, c.x, c.y, c.z, c.rad)) gl.drawElements(gl.TRIANGLES, c.count, gl.UNSIGNED_INT, c.start * 4);
  drawTrees(treeP, vp, eye, planes, Q.treeD, [Q.treeD - 200, Q.treeD], Q.hiD);
  u = common(shapeP, eye); gl.uniformMatrix4fv(u.uVP, false, vp); drawShapes(boxes); drawShapes(balls);
  u = common(bodyP, eye); gl.uniformMatrix4fv(u.uVP, false, vp); gl.uniformMatrix4fv(u.uShM, false, lvp); bodyDraw();
  u = common(riderP, eye); gl.uniform1f(u.uRL, R.mode === 'ski' ? lampData[clamp(Math.round((R.z - DET.z0) / CELL), 0, NZ - 1) * NX + clamp(Math.round((R.x - DET.x0) / CELL), 0, NX - 1)] / 255 * env.lights : 0); gl.uniformMatrix4fv(u.uVP, false, vp); gl.uniformMatrix4fv(u.uShM, false, lvp); riderDraw(riderP);
  u = common(skyP, eye); gl.uniform3fv(u.uCF, view.f); gl.uniform3fv(u.uCR, view.r); gl.uniform3fv(u.uCU, view.u);
  const th = Math.tan(fov / 2); gl.uniform2f(u.uTan, th * asp, th); gl.uniform1f(u.uCloud, env.cloud);
  gl.uniform1f(u.uCu, sky.cu * (1 - env.snow)); gl.uniform1f(u.uAur, sky.aur); gl.uniform1f(u.uFire, sky.fire); gl.uniform1f(u.uBow, sky.bow); gl.uniform1f(u.uHalo, sky.halo);
  gl.uniform1f(u.uMetK, sky.met ? sky.met.k : 0); if (sky.met) { gl.uniform3fv(u.uMetA, sky.met.a); gl.uniform3fv(u.uMetB, sky.met.b); }
  gl.bindVertexArray(skyVao); gl.drawArrays(gl.TRIANGLES, 0, 3);
  // 云海
  gl.depthMask(false); gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
  if (env.sea > .01) { u = common(seaP, eye); gl.uniformMatrix4fv(u.uVP, false, vp); gl.uniform1f(u.uCY, SEA_Y); gl.uniform1f(u.uR, 52000); gl.uniform1f(u.uSea, env.sea);
    gl.uniform1i(u.uHgt, 3); gl.uniform4fv(u.uHRect, HRECT); gl.drawArrays(gl.TRIANGLES, 0, 3); }

  // 雪痕（把雪面压暗一点）
  gl.depthMask(false); gl.enable(gl.BLEND);
  if (trail.length > 1) {
    let k = 0; const d = trailData;
    for (let i = 1; i < trail.length; i++) { const a = trail[i - 1], b = trail[i]; if (a.length < 2 || b.length < 2) continue;
      if (Math.abs(a[0] - eye[0]) > 900 || Math.abs(a[2] - eye[2]) > 900) continue;
      const q = (p, o) => { const w = p.length > 7 ? p[7] : .2; d[k++] = p[0] + p[3] * o * w; d[k++] = hAt(p[0] + p[3] * o * w, p[2] + p[5] * o * w) + .04; d[k++] = p[2] + p[5] * o * w; d[k++] = o; d[k++] = p[6]; d[k++] = p[3]; d[k++] = p[4]; d[k++] = p[5]; d[k++] = p[8] || 0; d[k++] = p[9] || 0; };   // 贴着地形放，不悬空也不埋进去
      q(a, -1); q(a, 1); q(b, -1); q(a, 1); q(b, 1); q(b, -1); }
    u = common(trailP, eye); gl.uniformMatrix4fv(u.uVP, false, vp); gl.blendFunc(gl.DST_COLOR, gl.ZERO);
    gl.bindVertexArray(trailVao); gl.bindBuffer(gl.ARRAY_BUFFER, trailBuf); gl.bufferSubData(gl.ARRAY_BUFFER, 0, d.subarray(0, k)); gl.drawArrays(gl.TRIANGLES, 0, k / TRS);
  }
  gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
  if (parts.length) { for (let i = 0; i < parts.length; i++) { const p = parts[i]; partData.set(p.p, i * 5); partData[i * 5 + 3] = p.life; partData[i * 5 + 4] = p.s; }
    u = common(pointP, eye); gl.uniformMatrix4fv(u.uVP, false, vp); gl.uniform1f(u.uPx, h / Math.tan(fov / 2) * .5);
    gl.bindVertexArray(partVao); gl.bindBuffer(gl.ARRAY_BUFFER, partBuf); gl.bufferSubData(gl.ARRAY_BUFFER, 0, partData.subarray(0, parts.length * 5)); gl.drawArrays(gl.POINTS, 0, parts.length); }
  if (env.petal > .01) { u = common(petalP, eye); gl.uniformMatrix4fv(u.uVP, false, vp); gl.uniform1f(u.uPx, h); gl.bindVertexArray(snowVao); gl.drawArrays(gl.POINTS, 0, (SNOWN * Q.petal * env.petal) | 0); }          // 樱花雪
  if (env.snow > 0) { u = common(snowP, eye); gl.uniformMatrix4fv(u.uVP, false, vp); gl.uniform1f(u.uPx, h); gl.bindVertexArray(snowVao); gl.drawArrays(gl.POINTS, 0, (SNOWN * env.snow) | 0); }
  gl.depthMask(true); gl.disable(gl.BLEND);
  if (HDR) postProcess(vp, eye);
  gl.enable(gl.DEPTH_TEST); gl.bindVertexArray(null);

  hud(dt, sp);
}

// ───────────────────────── 界面 ─────────────────────────
const DIFF = { easy: ['初级', '#49b868'], intermediate: ['中级', '#e0523f'], advanced: ['高级', '#111'], expert: ['专家', '#111'], freeride: ['野雪', '#e9a23b'] };
let paused = false, hudT = 0, nearLift = null;
function show(id, on) { $(id).classList.toggle('on', on); }
function nearestPiste() {
  let best = null, bd = 60;
  for (const p of D.pistes) for (let i = 0; i + 1 < p.pts.length; i++) {
    const a = p.pts[i], b = p.pts[i + 1], dx = b[0] - a[0], dz = b[1] - a[1], t = clamp(((R.x - a[0]) * dx + (R.z - a[1]) * dz) / (dx * dx + dz * dz || 1), 0, 1), d = Math.hypot(R.x - a[0] - dx * t, R.z - a[1] - dz * t) - p.hw;
    if (d < bd) { bd = d; best = p; }
  }
  return best;
}
function hud(dt, sp) {
  hudT -= dt; if (hudT > 0) return; hudT = .12;
  if (R.mode === 'lift') { const p = R.lift.at(R.ls); $('h-alt').textContent = '海拔 ' + Math.round(p[1]) + ' m · 缆车上'; $('h-name').textContent = R.lift.en; $('h-sub').textContent = R.lift.ja; $('h-speed').textContent = '—'; cue('E 直接到站 · 按住鼠标拖动看风景'); return; }
  if (R.mode !== 'ski') return;
  $('h-speed').textContent = Math.round((R.air ? Math.hypot(R.v[0], R.v[2]) : sp) * 3.6);   /* 空中只算水平速度：起跳往上的速度不算 */ $('h-drop').textContent = Math.max(0, Math.round(R.top - R.y));
  // 几条道并排或交汇的地方，道名以前每 0.12 秒在两条之间来回跳；现在只要人还在原来那条道里就不换
  const cur = D.pistes[R.piste === undefined ? lastPiste : R.piste], p = cur && pisteNear(cur, R.x, R.z).d < 3 ? cur : nearestPiste(), n = nAt(R.x, R.z), slope = Math.round(Math.acos(clamp(n[1], 0, 1)) * 57.3);
  $('h-alt').textContent = '海拔 ' + Math.round(R.y) + ' m' + (p ? ' · ' + DIFF[p.diff][0] : ' · 道外');
  $('h-name').textContent = p ? p.en : '林间野雪'; $('h-sub').textContent = (p ? p.ja + '　' : '') + '坡度 ' + slope + '°';
  nearLift = null; for (const l of D.lifts) if (Math.hypot(l.pts[0][0] - R.x, l.pts[0][1] - R.z) < 70) nearLift = l;
  cue(R.fall > 0 ? '摔了一跤' : nearLift && sp < 12 ? 'E 上车 · ' + nearLift.en : '');
}
let cueT = 0;
function cue(t) { if (cueT > 0 && !cue.force) return; const c = $('cue'); if (t) c.textContent = t; c.classList.toggle('on', !!t); }
function boardLift(l) { R.mode = 'lift'; R.lift = l; R.ls = 0; R.v = [0, 0, 0]; lookYaw = lookPitch = 0; }
function leaveLift() {
  const l = R.lift, top = l.pts[1]; let best = 0, bd = 1e9;
  D.pistes.forEach((p, i) => { const d = Math.hypot(p.pts[0][0] - top[0], p.pts[0][1] - top[1]); if (d < bd) { bd = d; best = i; } });
  if (bd < 260) startAt(best); else { R.x = top[0] + l.dir[0] * 14; R.z = top[1] + l.dir[1] * 14; R.y = hAt(R.x, R.z); R.th = Math.atan2(l.dir[0], l.dir[1]); R.v = [0, 0, 0]; R.top = R.y; R.mode = 'ski'; camPos = null; if (trail.length) trail.push([NaN]); }
}
// 地图
const mc = $('mapc'), mx = mc.getContext('2d'); let mapS = 1, mapBg = null;
function buildMapBg() {
  const c = document.createElement('canvas'); c.width = SNX; c.height = SNZ; const x = c.getContext('2d'), im = x.createImageData(SNX, SNZ), L = norm([-.6, .7, -.4]);
  for (let j = 0; j < SNZ; j++) for (let i = 0; i < SNX; i++) { const gi = Math.min(i * 2, NX - 2), gj = Math.min(j * 2, NZ - 2), o = gj * NX + gi, h = DET.h;
    const n = norm([h[o] - h[o + 1], CELL * .55, h[o] - h[o + NX]]), s = clamp(dot(n, L) * 1.1 + .1, 0, 1), f = forest[o] * .5, k = (j * SNX + i) * 4;
    im.data[k] = lerp(150 + 105 * s, 40 + 50 * s, f); im.data[k + 1] = lerp(165 + 90 * s, 60 + 55 * s, f); im.data[k + 2] = lerp(190 + 65 * s, 62 + 50 * s, f); im.data[k + 3] = 255; }
  x.putImageData(im, 0, 0); mapBg = c;
}
const mapXY = p => [(p[0] - DET.x0) * mapS, (p[1] - DET.z0) * mapS];
function drawMap() {
  const H = Math.min(innerHeight * .78, (innerWidth * .52) * DET.d / DET.w), Wd = H * DET.w / DET.d, dpr = Math.min(devicePixelRatio || 1, 2);
  mc.style.width = Wd + 'px'; mc.style.height = H + 'px'; mc.width = Wd * dpr; mc.height = H * dpr; mapS = Wd / DET.w; mx.setTransform(dpr, 0, 0, dpr, 0, 0);
  if (!mapBg) buildMapBg(); mx.imageSmoothingQuality = 'high'; mx.drawImage(mapBg, 0, 0, Wd, H);
  mx.lineCap = mx.lineJoin = 'round';
  for (const l of D.lifts) { mx.strokeStyle = 'rgba(20,24,30,.8)'; mx.setLineDash([5, 4]); mx.lineWidth = 1.2; mx.beginPath(); mx.moveTo(...mapXY(l.pts[0])); mx.lineTo(...mapXY(l.pts[1])); mx.stroke(); }
  mx.setLineDash([]);
  for (const pass of [0, 1]) for (const p of D.pistes) { const dark = p.diff === 'advanced' || p.diff === 'expert';
    mx.strokeStyle = pass ? DIFF[p.diff][1] : (dark ? 'rgba(255,255,255,.85)' : 'rgba(0,0,0,.25)'); mx.lineWidth = pass ? 2.4 : 4.2;
    mx.beginPath(); p.pts.forEach((q, i) => { const [x, y] = mapXY(q); i ? mx.lineTo(x, y) : mx.moveTo(x, y); }); mx.stroke(); }
  if (R.mode !== 'title') { const [x, y] = mapXY([R.x, R.z]); mx.fillStyle = '#fff'; mx.strokeStyle = '#1a7cff'; mx.lineWidth = 3; mx.beginPath(); mx.arc(x, y, 5.5, 0, 7); mx.fill(); mx.stroke(); }
  mx.fillStyle = 'rgba(10,16,24,.8)'; mx.font = '12px serif';
  for (const pk of D.peaks) { if (!inDet(pk.p[0], pk.p[1])) continue; const [x, y] = mapXY(pk.p); mx.fillText('▲ ' + pk.name + ' ' + Math.round(pk.ele), x + 4, y + 4); }
}
function openMap(on) { show('map', on); if (on) { drawMap(); paused = R.mode !== 'title'; show('pause', false); } else paused = false; show('title', !on && R.mode === 'title'); }
// 每开一程，左上角浮出一张"章节卡"：第几程、雪道名、一句按时辰写的话（几秒后淡掉）
const LINES = [[5, '天还没亮，雪先亮了'], [7.5, '太阳从山后面爬上来'], [10, '雪还没被人踩过'], [13, '风停了，听得见板刃'], [15.3, '影子拉得比人还长'],
  [17, '天边烧起来了'], [19, '灯一盏盏亮起来'], [24, '只剩月亮和雪']];
let chapN = 0, chapT = 0;
function chapter(pi) { const el = $('chap'); if (!el) return; const p = D.pistes[pi]; chapN++;
  let line = LINES[0][1]; for (const [h, t] of LINES) if (env.clock < h) { line = t; break; }
  if (sky.aur > .3) line = '北边的天上有光在流'; else if (sky.fire > .4) line = '天边烧起来了';
  const num = '一二三四五六七八九十'[(chapN - 1) % 10];
  el.querySelector('.n').textContent = '第 ' + num + ' 程'; el.querySelector('.t').textContent = p.en || p.ja || ''; el.querySelector('.s').textContent = line;
  el.classList.add('on'); clearTimeout(chapT); chapT = setTimeout(() => el.classList.remove("on"), 5500); }
function gestHint() { let seen = false; try { seen = localStorage.getItem('rusutsu.hint2') === '1'; } catch (e) {} if (seen) return; const g = $('gh'); g.classList.add('on'); paused = true;
  g.onpointerdown = e => { e.stopPropagation(); e.preventDefault(); g.classList.remove('on'); paused = false; try { localStorage.setItem('rusutsu.hint2', '1'); } catch (e) {} cv.focus({ preventScroll: true }); }; }
function begin(pi) { audio(); startAt(pi); cueT = 0; cue(""); chapter(pi); show('title', false); show('map', false); show('pause', false); show('hud', true); paused = false; cv.focus({ preventScroll: true }); showTouch(touchFirst); gestHint(); }
let touchFirst = false;
mc.addEventListener('click', e => {
  const r = mc.getBoundingClientRect(), x = e.clientX - r.left, y = e.clientY - r.top; let best = -1, bd = 16;
  D.pistes.forEach((p, i) => { for (let k = 0; k + 1 < p.pts.length; k++) { const a = mapXY(p.pts[k]), b = mapXY(p.pts[k + 1]), dx = b[0] - a[0], dy = b[1] - a[1], t = clamp(((x - a[0]) * dx + (y - a[1]) * dy) / (dx * dx + dy * dy || 1), 0, 1), d = Math.hypot(x - a[0] - dx * t, y - a[1] - dy * t); if (d < bd) { bd = d; best = i; } } });
  if (best >= 0) begin(best);
});
{ const list = $('plist'); D.pistes.map((p, i) => [p, i]).sort((a, b) => b[0].top - a[0].top).forEach(([p, i]) => {
    const d = document.createElement('div'); d.innerHTML = `<span><span class="dot" style="background:${DIFF[p.diff][1]};${DIFF[p.diff][1] === '#111' ? 'border:1px solid #ccc' : ''}"></span>${p.en}</span><i>${DIFF[p.diff][0]} · 落差 ${p.top - p.bottom} m</i>`; d.onclick = () => begin(i); list.appendChild(d); }); }
// 默认从 Heavenly View 出发：伊索拉山顶往东南滑，早上正对着太阳
const START = Math.max(0, D.pistes.findIndex(p => p.en === 'Heavenly View'));
$('go').onclick = () => begin(START); $('pick').onclick = () => { audio(); openMap(true); }; $('mapx').onclick = () => openMap(false);
$('p-assist').onclick = () => setAssist(!assist); $('p-assist').textContent = '操控：' + (assist ? '辅助' : '专业');
$('p-mus').onclick = () => { if (AC) setMusic(!music.on); else { music.on = !music.on; $('p-mus').textContent = '音乐：' + (music.on ? '开' : '关'); } }; $('p-mus').textContent = '音乐：' + (music.on ? '开' : '关');
$('p-q').onclick = () => setQual((qi + 1) % 3); $('p-q').textContent = '画质：' + Q.name; $('p-photo').onclick = () => { togglePause(false); photoMode(true); };
$('help').onclick = () => { show('pause', true); show('title', false); }; $('resume').onclick = () => togglePause(false); $('p-map').onclick = () => openMap(true); $('p-top').onclick = () => begin(lastPiste);
function togglePause(on) { if (R.mode === 'title') { show('pause', false); show('title', true); return; } paused = on; show('pause', on); show('map', false); if (!on) cv.focus({ preventScroll: true }); showTouch(touchFirst && !on); }
$('stats').textContent = `${D.pistes.length} 条雪道 · ${D.lifts.length} 条缆车 · ${Math.round(treeCount / 1000)} 千棵树和 ${sakuraCount} 棵雪中樱，没有一棵是人种的　｜　${D.credits.join('　')}`;
$('credits').textContent = D.credits.join('　·　') + '　·　画面和声音全部由代码实时生成';

addEventListener('keydown', e => {
  if (e.repeat) { if (e.code === 'Space') e.preventDefault(); return; } keys[e.code] = true; audio();
  if (e.code === 'KeyP') { photoMode(!photo.on); return; }
  if (photo.on) {
    if (e.code === 'KeyF') photo.filt = (photo.filt + 1) % FILTERS.length;
    if (e.code === 'KeyG') photo.dof = !photo.dof;
    if (e.code === 'BracketLeft') photo.focus = Math.max(1, photo.focus / 1.2); if (e.code === 'BracketRight') photo.focus = Math.min(3000, photo.focus * 1.2);
    if (e.code === 'Minus') photo.aper = Math.max(1, photo.aper - 1); if (e.code === 'Equal') photo.aper = Math.min(20, photo.aper + 1);
    if (e.code === 'KeyR') photo.focus = Math.max(1, vlen(sub([R.x, R.y + 1, R.z], photo.pos)));
    if (e.code === 'Escape') photoMode(false);
    if (e.code === 'KeyT') { let i = TIMES.findIndex(t => t.clock > env.clock + .05); if (i < 0) i = 0; env.clock = TIMES[i].clock; setEnv(); }
    if (e.code === 'KeyX') { env.wi = (env.wi + 1) % WEATHER.length; setEnv(); }
    photoHint(); if (e.code === 'Space') e.preventDefault(); return;
  }
  if (e.code === 'Space') e.preventDefault();
  if (e.code === 'Enter' && R.mode === 'title') begin(START);
  if (e.code === 'Escape' || e.code === 'KeyH') { if ($('map').classList.contains('on')) openMap(false); else togglePause(!paused); }
  if (e.code === 'KeyN' && AC) setMusic(!music.on);
  if (e.code === 'KeyG' && R.mode !== 'title') setAssist(!assist);
  if (e.code === 'KeyM' || e.code === 'KeyB') openMap(!$('map').classList.contains('on'));
  if (e.code === 'KeyT') { let i = TIMES.findIndex(t => t.clock > env.clock + .05); if (i < 0) i = 0; env.clock = TIMES[i].clock; setEnv(); }
  if (e.code === 'KeyL') { env.flow = !env.flow; setEnv(); }
  if (e.code === 'KeyQ' && !photo.on) setQual((qi + 1) % 3);
  if (e.code === 'KeyX') { env.wi = (env.wi + 1) % WEATHER.length; setEnv(); }
  if (e.code === 'KeyV') nextView();
  if (e.code === 'KeyR' && R.mode !== 'title') begin(lastPiste);
  if (e.code === 'KeyE') { if (R.mode === 'lift') { R.ls = R.lift.len; } else if (R.mode === 'ski' && nearLift) boardLift(nearLift); }
});
addEventListener('keyup', e => { keys[e.code] = false; if (e.code === 'Space' && R.mode === 'ski' && !R.air && !photo.on) jumpQ = true; });
addEventListener('blur', () => { for (const k in keys) keys[k] = false; mouseDrag = false; ctl.on = false; });
// —— 鼠标 / 触屏 ——
// 纯鼠标：按住左键左右拖 = 转向，镜头一起转；右键刹车（空中抓板）；滚轮或中键起跳
// 触屏：手指在画面上左右拖转弯；右下角三个按钮：跳（按住蓄力）、加速、刹车
cv.tabIndex = 0; cv.style.outline = 'none';
const riding = () => R.mode === 'ski' && !paused && !photo.on;
// 一根手指 / 一个鼠标键搞定全部动作：左右拖转弯，往上推蓄力、松开或拉回来起跳，往下拉刹车；空中左右拖转体，抓板自动
const gest = { on: false, y0: 0, lx: 0, ly: 0, t: 0 };
const gnow = () => self.__ski && __ski.fixed ? time * 1000 : performance.now();   // 测试脚本用固定步长时按游戏里的钟算，结果不随机器快慢变
function gestStart(x, y) { gest.on = true; gest.y0 = gest.ly = y; gest.lx = x; gest.ax = gest.ay = 0; gest.t = gnow(); }
function gestMove(x, y) { if (!gest.on) return;
  // 一整趟都按着拖，手难免慢慢上下漂：以前上下的基准钉死在按下那一点，漂出 45 像素就莫名其妙刹车或蓄力起跳。
  // 现在基准线跟着手走：斜着拖（左右为主）时竖直那部分不算；停着不动也每秒往手的位置挪 40 像素。只有明确地快推/快拉才算数
  const now = gnow(), dx = x - gest.lx, dyS = y - gest.ly, el = clamp((now - gest.t) / 1000, 0, .1); gest.lx = x; gest.ly = y; gest.t = now;
  { const k = Math.exp(-el / .25); gest.ax = (gest.ax || 0) * k + Math.abs(dx); gest.ay = (gest.ay || 0) * k + Math.abs(dyS); }   // 最近四分之一秒里横着走得多还是竖着走得多
  if (!keys.Gest && !keys.GestB) { if (gest.ax > gest.ay) gest.y0 += dyS; const d = y - gest.y0; gest.y0 += Math.sign(d) * Math.min(Math.abs(d), el * 40); }
  const dy = y - gest.y0, up = dy < -45;
  if (keys.Gest && dy > -20) { keys.Gest = false; if (R.mode === 'ski' && !R.air) jumpQ = true; }   // 推上去再拉回来：起跳
  else if (up && !R.air) keys.Gest = true;
  keys.GestB = dy > (keys.GestB ? 22 : 45); }   // 刹车带一点回差：拉下去后手稍微松一点不会断断续续
function gestEnd() { if (keys.Gest && R.mode === 'ski' && !R.air) jumpQ = true; keys.Gest = keys.GestB = false; gest.on = false; }
let drag = null;
cv.addEventListener('contextmenu', e => e.preventDefault());
cv.addEventListener('pointerdown', e => {
  audio(); cv.focus({ preventScroll: true }); const touch = e.pointerType === 'touch'; if (touch) showTouch(true);
  if (!touch && riding()) { mouseMode = true; if (e.button === 0) { mouseDrag = true; ctl.on = true; ctl.acc = 0; ctl.aim = NaN; gestStart(e.clientX, e.clientY); try { cv.setPointerCapture(e.pointerId); } catch (err) {} } if (e.button === 2) keys.MouseR = true; if (e.button === 1) { jumpQ = true; e.preventDefault(); } return; }   // 左键按住拖 = 转向 + 转视角；右键刹车（空中抓板）
  drag = { x: e.clientX, y: e.clientY, touch }; if (!touch) keys.MouseLook = true; try { cv.setPointerCapture(e.pointerId); } catch (err) {} });
addEventListener('pointermove', e => {
  if (e.pointerType === 'mouse' && riding() && !drag) { if (mouseDrag) { ctl.acc += e.movementX; gestMove(e.clientX, e.clientY); } return; }
  if (!drag) return;
  if (drag.touch && R.mode === 'ski' && !photo.on) { if (!ctl.on) { ctl.on = true; ctl.acc = 0; ctl.aim = NaN; drag.lx = drag.x; } ctl.acc += (e.clientX - drag.lx) * 1.5; drag.lx = e.clientX; if (!gest.on) gestStart(drag.x, drag.y); gestMove(e.clientX, e.clientY); }   // 手机屏小：同样拖一段转得多一点
  else if (photo.on) { photo.yaw -= e.movementX * .004; photo.pitch = clamp(photo.pitch - e.movementY * .004, -1.4, 1.4); }
  else { lookYaw -= e.movementX * .005; lookPitch = clamp(lookPitch + e.movementY * .004, -.7, .9); } });
cv.addEventListener('wheel', e => { e.preventDefault();
  if (photo.on) { photo.fov = clamp(photo.fov * Math.exp(e.deltaY * .001), .15, 1.7); photoHint(); return; }
  if (riding() && !R.air && Math.abs(e.deltaY) > 4) { R.charge = Math.max(R.charge, .6); jumpQ = true; } }, { passive: false });
const endDrag = e => { if (e && e.pointerType === 'mouse') { if (e.button === 0) mouseDrag = ctl.on = false; if (e.button === 2) keys.MouseR = false; } if (drag && drag.touch) ctl.on = false; gestEnd(); drag = null; touchSteer = touchY = 0; keys.MouseLook = false; };
addEventListener('pointerup', endDrag); cv.addEventListener('pointercancel', endDrag);
addEventListener('keydown', e => { if (['KeyA', 'KeyD', 'ArrowLeft', 'ArrowRight'].includes(e.code)) mouseMode = false; if (e.code.startsWith('Arrow')) e.preventDefault(); });
// 屏幕下方一条细线标出鼠标方向盘的位置
function steerMark() { const m = $('steer'); if (!m) return; m.classList.toggle('on', mouseMode && riding()); m.firstElementChild.style.left = (50 + clamp(R.steer || 0, -1, 1) * 50) + '%'; }
// 触屏按钮
function showTouch(on) { $('touch').classList.toggle('on', on && R.mode === 'ski'); document.body.classList.toggle('touchui', on && R.mode === 'ski'); }
for (const [id, k] of [['t-jump', 'BtnJump'], ['t-go', 'BtnGo'], ['t-brake', 'BtnBrake']]) {
  const b = $(id); if (!b) continue; b.addEventListener('pointerdown', e => { e.preventDefault(); e.stopPropagation(); audio(); keys[k] = true; b.setPointerCapture(e.pointerId); });
  const up = e => { if (!keys[k]) return; keys[k] = false; if (k === 'BtnJump' && R.mode === 'ski' && !R.air) jumpQ = true; };
  b.addEventListener('pointerup', up); b.addEventListener('pointercancel', up); b.addEventListener('contextmenu', e => e.preventDefault()); }
$('t-pause').addEventListener('click', () => togglePause(true));
for (const id of ['h-view', 't-view']) $(id).addEventListener('pointerdown', e => { e.stopPropagation(); e.preventDefault(); nextView(); });
const coarse = matchMedia('(pointer: coarse)').matches;
if (coarse) { touchFirst = true; try { if (localStorage.getItem('rusutsu.q') === null) setQualQuiet(0); } catch (e) { setQualQuiet(0); } }   // 手机默认低画质

setEnv();
show('load', false); show('title', true);
self.__ski = { setFit, fits: OUTFITS, step: n => { for (let i = 0; i < (n || 1); i++) frame(performance.now(), true); }, ctl, rig, settle: n => { for (let i = 0; i < n; i++) drawRider(); }, jump: () => { jumpQ = true; }, treeX, treeZ, hAt, cam: () => camPos, pdir, setAssist, stepRider, keys, R, env, D, sky, perf, setEnv, begin, photo, photoMode, setQual, treeCount, post, HDR, sakuraSpots, state: () => ({ mode: R.mode, x: R.x, y: R.y, z: R.z, kmh: (R.air ? Math.hypot(R.v[0], R.v[2]) : vlen(R.v)) * 3.6, air: R.air }) };
requestAnimationFrame(frame);
})();
