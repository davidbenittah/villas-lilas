/* Villas Lilas - maquette. Récit collé (formations de cartes), plan, chantier, prix, message, feuille. Sans bibliothèque. */
(() => {
'use strict';
const D = window.VILLAS;
const doc = document.documentElement;
const ANIME = doc.classList.contains('js');
const $ = (s, r = document) => r.querySelector(s);
const $$ = (s, r = document) => [...r.querySelectorAll(s)];
const clamp = (v, a = 0, b = 1) => Math.min(b, Math.max(a, v));
const mix = (a, b, t) => a + (b - a) * t;
const RAD = Math.PI / 180, PERSP = 1400;
const SORTIE = 'cubic-bezier(.23,1,.32,1)', TIROIR = 'cubic-bezier(.32,.72,0,1)', ENTRE = 'cubic-bezier(.77,0,.175,1)';
const doux = t => t * t * (3 - 2 * t);
const norm = d => ((d + 180) % 360 + 360) % 360 - 180;
const m2 = n => String(n).replace(/\B(?=(\d{3})+$)/g, ' ');
const FL = '<svg class="fl" viewBox="0 0 24 24" aria-hidden="true"><use href="#fl"/></svg>';
const lotDe = id => D.lots.find(l => l.id === id);
const etat = { vue: 'plan', devise: 'eur', projet: 'vivre', demande: 'visite', delai: 'court', lot: null };
if ('scrollRestoration' in history) history.scrollRestoration = 'manual';

/* ---------- ressort amorti, interruptible (réponse en secondes, amorti 1 = sans rebond) */
function ressort({ de, vers, v = 0, reponse = .35, amorti = 1, maj, fin }) {
  const k = (2 * Math.PI / reponse) ** 2, c = 4 * Math.PI * amorti / reponse;
  let x = de, vel = v, t0 = performance.now(), actif = true, id = 0;
  const pas = now => {
    if (!actif) return;
    let dt = Math.min(.064, (now - t0) / 1000); t0 = now;
    while (dt > 0) { const h = Math.min(dt, .004); vel += (-k * (x - vers) - c * vel) * h; x += vel * h; dt -= h; }
    if (Math.abs(x - vers) < .5 && Math.abs(vel) < 6) { actif = false; x = vers; maj(x); if (fin) fin(); return; }
    maj(x); id = requestAnimationFrame(pas);
  };
  id = requestAnimationFrame(pas);
  return { stop() { actif = false; cancelAnimationFrame(id); return { x, v: vel }; } };
}
const vitesse = hist => { // px/s sur les 100 dernières ms
  if (hist.length < 2) return 0;
  const b = hist[hist.length - 1]; let a = hist[0];
  for (const h of hist) if (b.t - h.t <= 100) { a = h; break; }
  return b.t > a.t ? (b.p - a.p) / (b.t - a.t) * 1000 : 0;
};
const projeter = v => (v / 1000) * .998 / (1 - .998);
const elastique = (d, dim) => (d * dim * .55) / (dim + .55 * Math.abs(d));

/* ---------- lettres une à une */
function lettres() {
  if (!ANIME) return;
  $$('[data-lettres]').forEach(racine => {
    const copie = racine.cloneNode(true);
    copie.querySelectorAll('br').forEach(b => b.replaceWith(' '));
    const texte = copie.textContent.replace(/\s+/g, ' ').trim();
    let k = 0;
    const passer = noeud => [...noeud.childNodes].forEach(n => {
      if (n.nodeType === 3) {
        const frag = document.createDocumentFragment();
        n.textContent.split(/(\s+)/).forEach(mot => {
          if (!mot) return;
          if (/^\s+$/.test(mot)) { frag.append(' '); return; }
          const m = document.createElement('span'); m.className = 'm';
          [...mot].forEach(ch => { const l = document.createElement('span'); l.className = 'l'; l.style.setProperty('--k', k++); l.textContent = ch; m.append(l); });
          frag.append(m);
        });
        n.replaceWith(frag);
      } else if (n.nodeName.toLowerCase() === 'svg') { n.classList.add('l'); n.style.setProperty('--k', k++); }
      else if (n.nodeType === 1 && n.nodeName !== 'BR') passer(n);
    });
    passer(racine);
    racine.style.setProperty('--n', k);
    if (!racine.closest('[aria-hidden="true"]')) {
      const vis = document.createElement('span'); vis.setAttribute('aria-hidden', 'true'); vis.append(...racine.childNodes);
      const sr = document.createElement('span'); sr.className = 'sr'; sr.textContent = texte;
      racine.append(sr, vis);
    }
  });
}

/* ---------- récit : une scène collée, 24 cartes, des formations */
const recit = $('.recit'), scene = $('.scene'), pile = $('.pile');
const cartes = $$('.carte', pile);
const rang = cartes.map(el => {
  let r = { k: -1, n: 0 };
  D.pieces.forEach((p, k) => { const n = p.photos.indexOf(el.dataset.photo); if (n >= 0) r = { k, n }; });
  return r;
});
const chap = { hero: $('.ch-hero'), temoin: $('.ch-temoin'), pieces: $('.ch-pieces'), cle: $('.ch-cle') };
const motsLi = $$('.mots li'), motFait = $('.mot-fait'), defile = $('.defile-piste');
const ECRANS = 9.4;
/* le récit dure LENT fois plus de défilement que ses 8,4 écrans de mise en scène : la valeur vient de --ecrans, dans la feuille de style */
const LENT = Math.max(1, ((parseFloat(getComputedStyle(doc).getPropertyValue('--ecrans')) || ECRANS) - 1) / (ECRANS - 1));
const visible = new Array(cartes.length).fill(0), opac = new Array(cartes.length).fill(0);
const planEl = $('#plan');
let vw = 0, vh = 0, cw = 220, tel = false, sceneH = 1, G = {};
let sm = 0, premier = true, tPrec = 0, phi = 0, phiVit = 0, reprise = 0, motActif = -1, masquee = null, defX = 0, defL = 0, jetonFait = 0;

/* gabarits des pièces : x, y et largeur en fractions de la zone, centre de la zone = 0 */
const GAB = [
  [{ x: 0, y: -.17, w: .8 }, { x: -.215, y: .3, w: .37 }, { x: .215, y: .3, w: .37 }],
  [{ x: -.2, y: -.37, w: .5 }, { x: .2, y: 0, w: .5 }, { x: -.12, y: .37, w: .5 }],
  [{ x: -.25, y: -.2, w: .47 }, { x: .25, y: -.13, w: .47 }, { x: -.25, y: .15, w: .47 }, { x: .25, y: .22, w: .47 }],
  [{ x: -.3, y: 0, z: 120, w: .44, ry: -32 }, { x: 0, y: 0, z: 0, w: .44, ry: -32 }, { x: .3, y: 0, z: -120, w: .44, ry: -32 }],
  [{ x: -.06, y: -.15, w: .74 }, { x: .27, y: .3, w: .36 }, { x: -.16, y: .33, w: .4 }],
  [{ x: -.27, y: -.32, w: .44 }, { x: 0, y: 0, w: .44 }, { x: .27, y: .32, w: .44 }],
  [{ x: -.31, y: .03, rz: -7, w: .4 }, { x: 0, y: -.05, z: 30, w: .44 }, { x: .31, y: .03, rz: 7, w: .4 }],
];

function mesurer() {
  vw = doc.clientWidth; tel = vw <= 720;
  sceneH = (ANIME && scene.offsetHeight) || innerHeight; vh = sceneH;
  /* m : la marge réelle du contenu ; axe : le bord gauche de la colonne de droite, le même pour le plan, le chantier, le lieu et le message */
  const m = tel ? 0 : parseFloat(getComputedStyle(planEl).paddingLeft) || 0, gout = parseFloat(getComputedStyle($('.chantier-colle')).columnGap) || 0;
  const axe = m + (vw - 2 * m - gout) * .92 / 1.92 + gout, col = vw - m - axe;
  cw = Math.round(tel ? clamp(vw * .3, 96, 170) : clamp(Math.min(vw * .167, vh * .26), 130, 250));
  doc.style.setProperty('--cw', cw + 'px');
  const R = 12 * cw * 1.07 / (2 * Math.PI);
  G = {
    R, tilt: -10, cy: vh * -.005, recul: R * .55,
    mc: tel ? 3 : 4, ml: tel ? 8 : 6, ms: tel ? .45 : .62, mg: cw * .06, mx: tel ? vw * -.37 : (vw - 2 * m) * -.269, my: vh * .05, mrx: 54, mrz: tel ? -20 : -30, mz: -140,
    A: tel ? vw * .5 : Math.min(vw * .46, (vh - 130) / 1.1), ax: vw * (tel ? .235 : .2), ay: 0,
    bw: cw * (tel ? 1.1 : 1.02), bg: cw * .06, by: vh * .02,
  };
  /* les photos d'une pièce remplissent la colonne de droite : chaque gabarit a son échelle et son centre */
  G.pc = GAB.map(g => {
    const x0 = Math.min(...g.map(c => c.x - c.w / 2)), x1 = Math.max(...g.map(c => c.x + c.w / 2));
    const A = tel ? G.A : Math.min(col / (x1 - x0), (vh - 130) / 1.1);
    return { A, x: tel ? G.ax : axe + col / 2 - vw / 2 - (x0 + x1) / 2 * A };
  });
  G.avant = PERSP / (PERSP - (R * Math.cos(G.tilt * RAD) - G.recul));
  const gap = parseFloat(getComputedStyle(defile).columnGap) || 0;
  defL = (defile.scrollWidth + gap) / 2;
  mesurerPas();
}

function anneau(i) {
  if (i >= 12) return { x: 0, y: G.cy, z: -G.recul - G.R * .4, rx: 0, ry: 0, rz: 0, s: .5, o: 0 };
  const th = norm(i * 30 + phi), r = th * RAD, a = G.tilt * RAD, zc = G.R * Math.cos(r), dos = Math.abs(th) > 90;
  return { x: G.R * Math.sin(r), y: G.cy - zc * Math.sin(a), z: zc * Math.cos(a) - G.recul, rx: G.tilt, ry: dos ? th - 180 * Math.sign(th) : th, rz: 0, s: 1, o: mix(.5, 1, (Math.cos(r) + 1) / 2) };
}
function mur(i) {
  const col = i % G.mc, lig = Math.floor(i / G.mc);
  const gx = (col - (G.mc - 1) / 2) * G.ms * (cw + G.mg), gy = (lig - (G.ml - 1) / 2) * G.ms * (cw / 1.5 + G.mg) - (sm - 1.65) * vh * .09;
  const g = G.mrz * RAD, a = G.mrx * RAD, x1 = gx * Math.cos(g) - gy * Math.sin(g), y1 = gx * Math.sin(g) + gy * Math.cos(g);
  return { x: G.mx + x1, y: G.my + y1 * Math.cos(a), z: y1 * Math.sin(a) + G.mz, rx: G.mrx, ry: 0, rz: G.mrz, s: G.ms, o: 1 };
}
const piece = k => i => {
  const p = rang[i], q = G.pc[D.pieces[k].gabarit];
  if (p.k === k) { const g = GAB[D.pieces[k].gabarit][p.n]; return { x: q.x + g.x * q.A, y: G.ay + g.y * q.A, z: g.z || 0, rx: 0, ry: g.ry || 0, rz: g.rz || 0, s: g.w * q.A / cw, o: 1 }; }
  return { x: q.x + (p.n - 1) * .22 * q.A, y: G.ay + (p.k > k ? .5 : -.5) * q.A, z: -60, rx: 0, ry: 0, rz: 0, s: .36 * q.A / cw, o: 0 };
};
function bande(i) {
  return { x: (i - 11.5) * (G.bw + G.bg) + (sm - 7.65) * vw * .55, y: G.by, z: 0, rx: 0, ry: 0, rz: 0, s: G.bw / cw, o: 1 };
}
const formations = [anneau, mur, ...D.pieces.map((_, k) => piece(k)), bande];
const tenues = [[0, .55], [1.3, 2], ...D.pieces.map((_, k) => [2.6 + .55 * k, 2.95 + .55 * k]), [6.9, 99]];

function poser(i, p) {
  const el = cartes[i], o = el === masquee ? 0 : p.o;
  opac[i] = p.o;
  if (o < .01) { if (visible[i]) { el.style.visibility = 'hidden'; visible[i] = 0; } return; }
  if (!visible[i]) { el.style.visibility = 'visible'; visible[i] = 1; }
  el.style.opacity = o.toFixed(3);
  el.style.transform = `translate3d(${p.x.toFixed(1)}px,${p.y.toFixed(1)}px,${p.z.toFixed(1)}px) rotateX(${p.rx.toFixed(2)}deg) rotateY(${p.ry.toFixed(2)}deg) rotateZ(${p.rz.toFixed(2)}deg) scale(${p.s.toFixed(4)})`;
}
function placer(s) {
  let j = 0;
  while (j < tenues.length - 1 && s >= tenues[j + 1][0]) j++;
  const fin = tenues[j][1], entre = s > fin && j < tenues.length - 1, t = entre ? (s - fin) / (tenues[j + 1][0] - fin) : 0;
  for (let i = 0; i < cartes.length; i++) {
    let p = formations[j](i);
    if (entre) {
      const q = formations[j + 1](i), e = doux(clamp(t * 1.35 - .35 * (i / 23)));
      const o = p.o > .01 && q.o < .01 ? p.o * (1 - clamp(e * 2)) : p.o < .01 && q.o > .01 ? q.o * clamp(e * 2 - 1) : mix(p.o, q.o, e);
      p = { x: mix(p.x, q.x, e), y: mix(p.y, q.y, e), z: mix(p.z, q.z, e), rx: mix(p.rx, q.rx, e), ry: mix(p.ry, q.ry, e), rz: mix(p.rz, q.rz, e), s: mix(p.s, q.s, e), o };
    }
    poser(i, p);
  }
}
function regler(el, o) {
  const v = o > .01;
  if (el._v !== v) { el.classList.toggle('visible', v); el._v = v; }
  if (v) el.style.opacity = o.toFixed(3);
}
function chapitres(s) {
  regler(chap.hero, 1 - clamp((s - .28) / .4));
  regler(chap.temoin, clamp((s - 1.05) / .3) * (1 - clamp((s - 2.02) / .28)));
  regler(chap.pieces, clamp((s - 2.32) / .26) * (1 - clamp((s - 6.3) / .3)));
  regler(chap.cle, clamp((s - 6.72) / .28));
  $('[data-lettres]', chap.temoin).style.setProperty('--r', clamp((s - 1.1) / .5).toFixed(3));
  $('[data-lettres]', chap.cle).style.setProperty('--r', clamp((s - 6.8) / .5).toFixed(3));
  // pendant une glissade, le mot de la pièce où l'on va s'allume dès le geste : la page répond avant que les photos aient bougé
  const sk = pas.verrou ? (pas.vers - recit.offsetTop) / (sceneH * LENT) : s;
  const k = clamp(Math.round((sk - 2.775) / .55), 0, D.pieces.length - 1);
  if (k !== motActif) {
    motActif = k;
    motsLi.forEach((li, i) => { li.classList.toggle('actif', i === k); li.style.setProperty('--o', i === k ? 1 : .3); });
    const jeton = ++jetonFait;
    motFait.classList.add('change');
    setTimeout(() => { if (jeton !== jetonFait) return; motFait.textContent = D.pieces[k].fait; motFait.classList.remove('change'); }, 150);
  }
}

/* ---------- boucle : une image demandée par le défilement, entretenue tant que quelque chose bouge */
const regle = $('.regle'), chantier = $('.chantier'), etapesLi = $$('.etapes li');
let boucle = 0, vague = 0, recitVu = true, barreBas = false;
function demander() { if (!boucle) boucle = requestAnimationFrame(image); }
function majChantier() {
  if (!ANIME) return;
  const r = chantier.getBoundingClientRect(), course = r.height - innerHeight;
  poserVague(clamp(Math.floor((course > 0 ? clamp(-r.top / course) : 0) * 4) + 1, 1, 4));
}
function poserVague(v) {
  if (v === vague) return;
  vague = v; chantier.dataset.vague = v;
  etapesLi.forEach(li => li.classList.toggle('actif', !ANIME || +li.dataset.vague === v));
}
function image(now) {
  boucle = 0;
  const dt = Math.min(.05, (now - tPrec) / 1000 || 0); tPrec = now;
  const maxi = doc.scrollHeight - innerHeight;
  regle.style.setProperty('--s', (maxi > 0 ? clamp(scrollY / maxi) : 0).toFixed(4));
  majChantier();
  // la barre ne suit pas la navigation : elle sort dès qu'on quitte le haut de la page
  const bas = scrollY > 24 || (pas.verrou && pas.vers > 24);
  if (bas !== barreBas) { barreBas = bas; doc.classList.toggle('bas', bas); if (bas) menu(false); }
  if (!ANIME) return;
  let encore = false;
  const cible = clamp((scrollY - recit.offsetTop) / (sceneH * LENT), 0, ECRANS - 1);
  // pendant une glissade la courbe est déjà lissée : le récit la suit de près ; sous le doigt ou la molette, il amortit
  sm = premier ? cible : sm + (cible - sm) * (1 - Math.exp(-dt / (pas.verrou ? .035 : .16)));
  premier = false;
  if (Math.abs(cible - sm) > .0004) encore = true; else sm = cible;
  if (recitVu) {
    if (sm < 1.35 && !glisse.actif && !F) {
      phiVit *= Math.pow(.998, dt * 1000);
      reprise = Math.abs(phiVit) > 8 ? 0 : Math.min(1, reprise + dt / 1.6);
      phi = norm(phi + (phiVit + 5 * reprise) * dt);
      encore = true;
    }
    placer(sm + 0);
    chapitres(sm);
    if (sm > 6.6 && defL > 0) { defX = (defX + dt * 44) % defL; defile.style.transform = `translate3d(${(-defX).toFixed(1)}px,0,0)`; encore = true; }
  }
  if (encore) demander();
}

/* anneau : il suit le doigt, garde l'élan, se reprend en plein mouvement */
const glisse = { suivi: false, actif: false, bouge: false, id: 0, x0: 0, y0: 0, phi0: 0, hist: [], cible: null };
function initAnneau() {
  pile.addEventListener('pointerdown', e => {
    const el = e.target.closest('.carte');
    glisse.bouge = false;
    if (!el || !ANIME || sm > .6 || cartes.indexOf(el) >= 12) return;
    Object.assign(glisse, { suivi: true, id: e.pointerId, x0: e.clientX, y0: e.clientY, phi0: phi, cible: el, hist: [{ t: e.timeStamp, p: e.clientX }] });
    phiVit = 0;
  });
  pile.addEventListener('pointermove', e => {
    if (!glisse.suivi || e.pointerId !== glisse.id) return;
    const dx = e.clientX - glisse.x0, dy = e.clientY - glisse.y0;
    if (!glisse.actif) {
      if (Math.abs(dx) < 6 || Math.abs(dx) < Math.abs(dy)) return;
      Object.assign(glisse, { actif: true, bouge: true, x0: e.clientX, phi0: phi });
      try { glisse.cible.setPointerCapture(e.pointerId); } catch (_) { /* pointeur déjà relâché */ }
    }
    phi = norm(glisse.phi0 + (e.clientX - glisse.x0) / (G.R * G.avant) / RAD);
    glisse.hist.push({ t: e.timeStamp, p: e.clientX });
    if (glisse.hist.length > 8) glisse.hist.shift();
    demander();
  });
  const lacher = e => {
    if (!glisse.suivi || e.pointerId !== glisse.id) return;
    glisse.suivi = false;
    if (glisse.actif) { glisse.actif = false; phiVit = clamp(vitesse(glisse.hist) / (G.R * G.avant) / RAD, -420, 420); reprise = 0; demander(); }
  };
  pile.addEventListener('pointerup', lacher);
  pile.addEventListener('pointercancel', lacher);
  pile.addEventListener('click', e => {
    const el = e.target.closest('.carte');
    if (!el) return;
    if (glisse.bouge) { glisse.bouge = false; return; }
    ouvrirGalerie(el.dataset.photo, el);
  });
}

/* ---------- feuille : fiche d'une villa et galerie ; fenêtre sur ordinateur, feuille qu'on tire vers le bas sur téléphone */
const feuille = $('#feuille'), voile = $('.voile'), contenu = $('.feuille-contenu'), poignee = $('.feuille-poignee');
const fond = [$('.barre'), $('main'), $('.pied'), $('.regle')];
let F = null;
function figer(oui) {
  if (oui) { doc.style.setProperty('--sb', innerWidth - doc.clientWidth + 'px'); doc.classList.add('fige'); } else doc.classList.remove('fige');
  fond.forEach(el => { el.inert = oui; });
}
function poserY(y) {
  if (!F) return;
  F.y = y;
  feuille.style.transform = `translate3d(0,${y.toFixed(1)}px,0)`;
  voile.style.opacity = clamp(1 - y / F.H).toFixed(3);
}
function ouvrir({ type, hash, origine, html, avant }) {
  if (F && F.ferme) return;
  const deja = !!F;
  contenu.innerHTML = html; contenu.scrollTop = 0;
  F = Object.assign(F || { focusAvant: document.activeElement }, { type, hash, origine });
  history.replaceState(null, '', '#' + hash);
  if (deja) { if (ANIME) contenu.animate([{ opacity: 0 }, { opacity: 1 }], { duration: 220, easing: 'ease-out' }); if (avant) avant(); return; }
  figer(true);
  voile.hidden = false; voile.style.opacity = 1; feuille.style.transform = '';
  feuille.show();
  const apres = avant ? avant() : null;
  if (tel) {
    F.H = feuille.offsetHeight;
    if (ANIME) { poserY(F.H); F.ressort = ressort({ de: F.H, vers: 0, reponse: .42, amorti: 1, maj: poserY }); }
  } else if (ANIME) {
    const r = feuille.getBoundingClientRect(), b = origine && origine.getBoundingClientRect();
    feuille.style.transformOrigin = b ? `${clamp((b.left + b.width / 2 - r.left) / r.width) * 100}% ${clamp((b.top + b.height / 2 - r.top) / r.height) * 100}%` : '50% 50%';
    feuille.animate([{ opacity: 0, transform: 'scale(.96)' }, { opacity: 1, transform: 'none' }], { duration: 280, easing: SORTIE });
    voile.animate([{ opacity: 0 }, { opacity: 1 }], { duration: 280, easing: 'ease-out' });
  }
  if (apres) apres();
  $('.feuille-fermer').focus({ preventScroll: true });
}
function fermer({ v = 0, puis } = {}) {
  if (!F || F.ferme) return;
  F.ferme = true;
  const fin = () => {
    feuille.close(); feuille.getAnimations().forEach(a => a.cancel());
    voile.hidden = true; feuille.style.transform = ''; contenu.innerHTML = ''; figer(false);
    const f = F.focusAvant; F = null;
    history.replaceState(null, '', location.pathname + location.search);
    if (f && f.focus && document.contains(f)) f.focus({ preventScroll: true });
    demander();
    if (puis) puis();
  };
  volRetour();
  if (!ANIME) { fin(); return; }
  if (tel) {
    if (F.ressort) F.ressort.stop();
    F.ressort = ressort({ de: F.y || 0, vers: F.H, v, reponse: .32, amorti: 1, maj: poserY, fin });
  } else {
    voile.style.opacity = 0;
    voile.animate([{ opacity: 1 }, { opacity: 0 }], { duration: 190, easing: 'ease-in' });
    feuille.animate([{ opacity: 1, transform: 'none' }, { opacity: 0, transform: 'scale(.97)' }], { duration: 190, easing: 'ease-in', fill: 'forwards' }).onfinish = fin;
  }
}
function initFeuille() {
  $('.feuille-fermer').addEventListener('click', () => fermer());
  voile.addEventListener('click', () => fermer());
  let tir = null;
  poignee.addEventListener('pointerdown', e => {
    if (!F || !tel) return;
    poignee.setPointerCapture(e.pointerId);
    if (F.ressort) F.ressort.stop();
    F.ferme = false;
    tir = { id: e.pointerId, y0: e.clientY - (F.y || 0), hist: [{ t: e.timeStamp, p: e.clientY }] };
  });
  poignee.addEventListener('pointermove', e => {
    if (!tir || e.pointerId !== tir.id || !F) return;
    const y = e.clientY - tir.y0;
    poserY(y < 0 ? -elastique(-y, F.H) : y);
    tir.hist.push({ t: e.timeStamp, p: e.clientY });
    if (tir.hist.length > 8) tir.hist.shift();
  });
  const lacher = e => {
    if (!tir || e.pointerId !== tir.id || !F) return;
    const v = vitesse(tir.hist), y = F.y || 0;
    tir = null;
    if (y + projeter(v) > F.H * .5 || v > 900) fermer({ v });
    else F.ressort = ressort({ de: y, vers: 0, v, reponse: .3, amorti: Math.abs(v) > 300 ? .8 : 1, maj: poserY });
  };
  poignee.addEventListener('pointerup', lacher);
  poignee.addEventListener('pointercancel', lacher);
  contenu.addEventListener('click', e => {
    const b = e.target.closest('[data-lot],[data-photo],[data-action]');
    if (!b || !F) return;
    if (b.dataset.lot) ouvrirFiche(b.dataset.lot);
    else if (b.dataset.photo) ouvrirGalerie(b.dataset.photo);
    else if (b.dataset.action === 'visite') { choisir('demande', 'visite'); fermer({ puis: () => aller('contact') }); }
  });
  document.addEventListener('keydown', e => {
    if (e.key === 'Escape') { if (F) fermer(); else menu(false); return; }
    if (F && F.type === 'galerie' && (e.key === 'ArrowRight' || e.key === 'ArrowLeft')) { e.preventDefault(); F.montrer(F.i + (e.key === 'ArrowRight' ? 1 : -1), e.key === 'ArrowRight' ? 1 : -1); }
  });
}

/* la photo de la carte vole jusqu'à la galerie, et revient */
const boite32 = r => { const h = Math.max(r.height, r.width / 1.5), w = h * 1.5; return { left: r.left + r.width / 2 - w / 2, top: r.top + r.height / 2 - h / 2, width: w, height: h }; };
const dedans32 = r => { const w = Math.min(r.width, r.height * 1.5), h = w / 1.5; return { left: r.left + (r.width - w) / 2, top: r.top + (r.height - h) / 2, width: w, height: h }; };
function vol(de, vers, src, duree, fin) {
  const im = new Image();
  im.className = 'vol'; im.alt = ''; im.src = src;
  im.style.width = de.width + 'px'; im.style.height = de.height + 'px';
  document.body.append(im);
  im.animate([
    { transform: `translate(${de.left}px,${de.top}px) scale(1)` },
    { transform: `translate(${vers.left}px,${vers.top}px) scale(${vers.width / de.width})` },
  ], { duration: duree, easing: TIROIR, fill: 'forwards' }).onfinish = () => fin(im);
}
function volRetour() {
  if (!ANIME || F.type !== 'galerie' || !F.zone) return;
  const id = D.photos[F.i].id, i = cartes.findIndex(c => c.dataset.photo === id), ancienne = masquee;
  masquee = null;
  if (i < 0 || opac[i] < .5 || !recitVu) { if (ancienne) demander(); return; }
  const carte = cartes[i], de = dedans32(F.zone.getBoundingClientRect()), vers = boite32(carte.getBoundingClientRect());
  masquee = carte; demander();
  $$('img', F.zone).forEach(im => { im.style.opacity = 0; });
  vol(de, vers, `img/c-${id}.webp`, 400, im => { masquee = null; demander(); requestAnimationFrame(() => im.remove()); });
}

function ouvrirGalerie(id, origine) {
  const i0 = Math.max(0, D.photos.findIndex(p => p.id === id));
  const carte = ANIME && origine && origine.classList.contains('carte') ? origine : null;
  const html = `<div class="gal" role="group" aria-label="Photos de la villa témoin">
<div class="gal-image"></div>
<div class="gal-bas"><p class="gal-legende"><span class="gal-titre"></span><span class="gal-compte"></span></p>
<div class="gal-nav"><button type="button" aria-label="Photo précédente">${FL}</button><button type="button" aria-label="Photo suivante">${FL}</button></div></div>
<div class="gal-vignettes">${D.photos.map((p, i) => `<button type="button" data-i="${i}" aria-label="${p.titre}"><img src="img/v-${p.id}.webp" alt="" width="240" height="160" loading="lazy"></button>`).join('')}</div>
</div>`;
  ouvrir({ type: 'galerie', hash: 'photos', origine, html, avant: () => initGalerie(i0, carte) });
}
function initGalerie(i0, carte) {
  const zone = $('.gal-image', contenu), tEl = $('.gal-titre', contenu), cEl = $('.gal-compte', contenu), bande = $('.gal-vignettes', contenu);
  const vignettes = $$('button', bande), nav = $$('.gal-nav button', contenu), n = D.photos.length;
  const montrer = (i, dir = 0) => {
    i = (i + n) % n; F.i = i;
    const p = D.photos[i], neuf = new Image();
    neuf.alt = p.titre; neuf.draggable = false; neuf.src = `img/g-${p.id}.webp`;
    $$('img', zone).forEach(a => { a.animate([{ opacity: getComputedStyle(a).opacity }, { opacity: 0 }], { duration: dir && ANIME ? 200 : 1, fill: 'forwards' }).onfinish = () => a.remove(); });
    zone.append(neuf);
    if (dir && ANIME) neuf.animate([{ opacity: 0, transform: `translateX(${dir * 28}px)` }, { opacity: 1, transform: 'none' }], { duration: 340, easing: SORTIE });
    tEl.textContent = p.titre; cEl.textContent = `${i + 1} / ${n}`;
    vignettes.forEach((b, k) => b.setAttribute('aria-current', k === i));
    const b = vignettes[i];
    bande.scrollTo({ left: b.offsetLeft - bande.clientWidth / 2 + b.offsetWidth / 2, behavior: dir && ANIME ? 'smooth' : 'auto' });
    [i + 1, i - 1].forEach(k => { new Image().src = `img/g-${D.photos[(k + n) % n].id}.webp`; });
    return neuf;
  };
  Object.assign(F, { montrer, zone });
  const premiere = montrer(i0);
  nav[0].addEventListener('click', () => montrer(F.i - 1, -1));
  nav[1].addEventListener('click', () => montrer(F.i + 1, 1));
  bande.addEventListener('click', e => { const b = e.target.closest('button'); if (b) montrer(+b.dataset.i, +b.dataset.i > F.i ? 1 : -1); });
  let g = null;
  zone.addEventListener('pointerdown', e => { g = { id: e.pointerId, x0: e.clientX, y0: e.clientY, actif: false, hist: [{ t: e.timeStamp, p: e.clientX }] }; });
  zone.addEventListener('pointermove', e => {
    if (!g || e.pointerId !== g.id) return;
    const dx = e.clientX - g.x0;
    if (!g.actif) { if (Math.abs(dx) < 8 || Math.abs(dx) < Math.abs(e.clientY - g.y0)) return; g.actif = true; g.x0 = e.clientX; try { zone.setPointerCapture(e.pointerId); } catch (_) { /* relâché */ } }
    const im = zone.lastElementChild;
    if (im) im.style.transform = `translateX(${(e.clientX - g.x0).toFixed(1)}px)`;
    g.hist.push({ t: e.timeStamp, p: e.clientX });
    if (g.hist.length > 8) g.hist.shift();
  });
  const lacher = e => {
    if (!g || e.pointerId !== g.id) return;
    const { actif, x0, hist } = g; g = null;
    if (!actif) return;
    const dx = e.clientX - x0, v = vitesse(hist), im = zone.lastElementChild;
    if (dx + projeter(v) * .25 < -70) montrer(F.i + 1, 1);
    else if (dx + projeter(v) * .25 > 70) montrer(F.i - 1, -1);
    else if (im) { im.animate([{ transform: `translateX(${dx}px)` }, { transform: 'none' }], { duration: 260, easing: SORTIE }); im.style.transform = ''; }
  };
  zone.addEventListener('pointerup', lacher);
  zone.addEventListener('pointercancel', lacher);
  if (!carte) return null;
  const de = boite32(carte.getBoundingClientRect()), vers = dedans32(zone.getBoundingClientRect());
  premiere.style.opacity = 0;
  masquee = carte; demander();
  return () => vol(de, vers, `img/c-${carte.dataset.photo}.webp`, 460, im => {
    premiere.style.opacity = '';
    im.animate([{ opacity: 1 }, { opacity: 0 }], { duration: 180, fill: 'forwards' }).onfinish = () => im.remove();
  });
}

function ouvrirFiche(id, origine) {
  const l = lotDe(id);
  if (!l) return;
  etat.lot = id; marquerLot(); majMessage();
  const i = D.lots.indexOf(l), avant = D.lots[(i + D.lots.length - 1) % D.lots.length], apres = D.lots[(i + 1) % D.lots.length];
  const lignes = [
    ['Terrain', `${m2(l.surface)} m²`], ['Villa', 'De plain-pied, plus de 300\u00a0m² bâtis'], ['Chambres', 'Quatre, chacune avec salle de bain et dressing'],
    ['Piscine', 'Solaire, à double bassin'], ['Fin de chantier', l.temoin ? 'Terminée, elle se visite' : `Annoncée pour ${l.fin}`],
    ['Prix', 'À partir de 350\u00a0000\u00a0€, selon le terrain'], ['Disponibilité', 'À confirmer avec le promoteur'],
  ];
  const texte = `Bonjour, je m'intéresse à la villa ${l.nom} des Villas Lilas à Ngaparou (terrain de ${m2(l.surface)} m²). Pouvez-vous me donner son prix et sa disponibilité ?`;
  const photos = l.temoin ? `<div class="fiche-photos">${['ext-13', 'salon-1', 'ext-11'].map(p => `<button type="button" data-photo="${p}" aria-label="Voir les photos"><img src="img/v-${p}.webp" alt="" width="240" height="160"></button>`).join('')}</div>` : '';
  const html = `<article class="fiche">
<div class="fiche-plan"><svg viewBox="280 120 750 1050" aria-hidden="true">${D.lots.map(x => `<polygon${x.id === id ? ' class="ici"' : ''} points="${x.points}"/>`).join('')}</svg></div>
<div class="fiche-texte">
<p class="fiche-sur">${l.temoin ? 'Villa témoin' : 'Villa'}</p>
<h2>${l.nom}</h2>
${photos}
<dl>${lignes.map(([a, b]) => `<div><dt>${a}</dt><dd>${b}</dd></div>`).join('')}</dl>
<div class="fiche-actions"><a class="bouton plein" href="https://wa.me/${D.wa}?text=${encodeURIComponent(texte)}" target="_blank" rel="noopener">Demander le prix de la ${l.nom} ${FL}</a><button class="bouton clair" type="button" data-action="visite">Organiser une visite</button></div>
<p class="fiche-note">Dates du calendrier publié par le promoteur.</p>
<p class="fiche-pas"><button type="button" data-lot="${avant.id}">${FL} ${avant.nom}</button><button type="button" data-lot="${apres.id}">${apres.nom} ${FL}</button></p>
</div></article>`;
  ouvrir({ type: 'fiche', hash: 'villa-' + id, origine, html });
}
function selonAdresse() {
  const h = decodeURIComponent(location.hash.slice(1));
  if (h === 'photos') { if (!F || F.type !== 'galerie') ouvrirGalerie(D.photos[0].id); return true; }
  if (h.startsWith('villa-') && lotDe(h.slice(6))) { if (!F || F.hash !== h) { $('#plan').scrollIntoView(); ouvrirFiche(h.slice(6)); } return true; }
  return false;
}

/* ---------- sélecteurs à segments */
function placerPouce(g, sec) {
  const b = $('button[aria-checked="true"]', g), p = $('.pouce', g);
  if (!b || !p) return;
  if (sec) p.style.transition = 'none';
  p.style.width = b.offsetWidth + 'px';
  p.style.transform = `translate(${b.offsetLeft}px,${b.offsetTop}px)`;
  if (sec) { p.getBoundingClientRect(); p.style.transition = ''; }
}
function choisir(groupe, val, focus) {
  const g = $(`.segments[data-groupe="${groupe}"]`);
  if (!g) return;
  $$('button', g).forEach(b => { const on = b.dataset.val === val; b.setAttribute('aria-checked', on); b.tabIndex = on ? 0 : -1; if (on && focus) b.focus(); });
  placerPouce(g);
  etat[groupe] = val;
  if (groupe === 'vue') $('.plan-scene').dataset.vue = val;
  else if (groupe === 'devise') devise(val);
  else majMessage();
}
function initSegments() {
  $$('.segments').forEach(g => {
    const boutons = $$('button', g);
    boutons.forEach(b => { b.tabIndex = b.getAttribute('aria-checked') === 'true' ? 0 : -1; b.addEventListener('click', () => choisir(g.dataset.groupe, b.dataset.val)); });
    g.addEventListener('keydown', e => {
      const d = e.key === 'ArrowRight' || e.key === 'ArrowDown' ? 1 : e.key === 'ArrowLeft' || e.key === 'ArrowUp' ? -1 : 0;
      if (!d) return;
      e.preventDefault();
      const i = boutons.findIndex(b => b.getAttribute('aria-checked') === 'true');
      choisir(g.dataset.groupe, boutons[(i + d + boutons.length) % boutons.length].dataset.val, true);
    });
    placerPouce(g, true);
    g.classList.add('pret');
  });
}
let jetonDevise = 0;
function devise(val) {
  const jeton = ++jetonDevise, roule = $('.roule'), ligne = $('.devise-ligne');
  const poser = () => { if (jeton !== jetonDevise) return; roule.textContent = roule.dataset[val]; ligne.textContent = ligne.dataset[val]; };
  if (!ANIME) { poser(); return; }
  roule.animate([{ transform: 'none', opacity: 1 }, { transform: 'translateY(-45%)', opacity: 0 }], { duration: 140, easing: 'ease-in' }).onfinish = () => {
    poser();
    roule.animate([{ transform: 'translateY(45%)', opacity: 0 }, { transform: 'none', opacity: 1 }], { duration: 340, easing: SORTIE });
    ligne.animate([{ opacity: 0 }, { opacity: 1 }], { duration: 340, easing: 'ease-out' });
  };
}

/* ---------- plan, message, menu, ancres */
const lotsEls = $$('.lot');
function marquerLot() { lotsEls.forEach(a => a.classList.toggle('choisi', a.dataset.lot === etat.lot)); if (etat.lot) montrerVilla(etat.lot); }
/* la villa survolée, lue à gauche du plan ; au départ, la villa témoin */
const villaEl = $('.plan-villa');
let villaVue = null;
function montrerVilla(id) {
  const l = lotDe(id) || D.lots.find(x => x.temoin);
  if (!l || !villaEl) return;
  lotsEls.forEach(a => a.classList.toggle('vu', a.dataset.lot === l.id));
  if (villaVue === l.id) return;
  const premier = villaVue === null;
  villaVue = l.id;
  $('.plan-villa-sur', villaEl).textContent = l.temoin ? 'Villa témoin' : 'Villa';
  $('.plan-villa-nom', villaEl).textContent = l.nom;
  $('.plan-villa-faits', villaEl).innerHTML = `Terrain de ${m2(l.surface)}\u00a0m²<br><span>${l.temoin ? 'Terminée, elle se visite' : 'Fin de chantier\u00a0: ' + l.fin}</span>`;
  $('button', villaEl).dataset.fiche = l.id;
  if (ANIME && !premier) $$('p', villaEl).forEach(el => el.animate([{ opacity: .25, transform: 'translateY(5px)' }, { opacity: 1, transform: 'none' }], { duration: 280, easing: SORTIE }));
}
function initPlan() {
  lotsEls.forEach(a => a.addEventListener('click', e => { e.preventDefault(); ouvrirFiche(a.dataset.lot, a); }));
  lotsEls.forEach(a => {
    a.addEventListener('pointerenter', e => { if (e.pointerType === 'mouse') montrerVilla(a.dataset.lot); });
    a.addEventListener('focus', () => montrerVilla(a.dataset.lot));
  });
  if (villaEl) { $('button', villaEl).addEventListener('click', e => ouvrirFiche(e.currentTarget.dataset.fiche, e.currentTarget)); montrerVilla(etat.lot); }
  const jauge = $('.jauge input'), sortieJ = $('.jauge output');
  const filtrer = () => {
    const v = +jauge.value; let n = 0;
    lotsEls.forEach(a => { const ok = lotDe(a.dataset.lot).surface >= v; a.classList.toggle('hors', !ok); n += ok; });
    jauge.parentElement.style.setProperty('--v', ((v - 720) / 342).toFixed(4));
    sortieJ.textContent = `${m2(v)} m², ${n} villa${n > 1 ? 's' : ''}`;
  };
  jauge.addEventListener('input', filtrer);
  filtrer();
  etapesLi.forEach(li => $('button', li).addEventListener('click', () => {
    if (!ANIME) { poserVagueCalme(+li.dataset.vague); return; }
    const course = chantier.offsetHeight - innerHeight;
    stopperPas();
    scrollTo({ top: chantier.getBoundingClientRect().top + scrollY + course * (+li.dataset.vague - .5) / 4, behavior: 'smooth' });
  }));
  if (!ANIME) { chantier.dataset.vague = 4; etapesLi.forEach(li => li.classList.add('actif')); }
}
function poserVagueCalme(v) { chantier.dataset.vague = v; }
function majMessage() {
  const l = etat.lot && lotDe(etat.lot);
  const texte = [
    "Bonjour, je m'intéresse aux Villas Lilas à Ngaparou" + (l ? `, en particulier à la villa ${l.nom} (terrain de ${m2(l.surface)} m²).` : '.'),
    { vivre: "C'est pour y vivre.", investir: "C'est pour investir.", deux: "C'est pour y vivre et pour investir." }[etat.projet],
    { visite: "J'aimerais visiter la villa témoin.", prix: l ? 'Pouvez-vous me donner son prix ?' : 'Pouvez-vous me donner le prix selon le terrain ?', echeancier: "Pouvez-vous m'envoyer l'échéancier de paiement ?", financement: 'Quelles sont les possibilités de financement ?' }[etat.demande],
    { court: 'Mon projet est à moins de 3 mois.', annee: "Mon projet est à moins d'un an.", tard: "Mon projet n'est pas encore daté." }[etat.delai],
  ].join(' ');
  const p = $('.message-texte');
  if (p.textContent !== texte) { p.textContent = texte; if (ANIME) p.animate([{ opacity: .35 }, { opacity: 1 }], { duration: 300, easing: 'ease-out' }); }
  $('.message-lot').textContent = l ? `${l.nom}, terrain de ${m2(l.surface)}\u00a0m²` : 'Pas encore choisie';
  $('.message-villa a').textContent = l ? 'Changer' : 'Choisir sur le plan';
  $('#envoi').href = `https://wa.me/${D.wa}?text=${encodeURIComponent(texte)}`;
}
const boutonMenu = $('.menu-bouton'), menuEl = $('#menu');
let minuterieMenu = 0;
function menu(ouvert) {
  if ((boutonMenu.getAttribute('aria-expanded') === 'true') === ouvert) return;
  boutonMenu.setAttribute('aria-expanded', ouvert);
  clearTimeout(minuterieMenu);
  if (ouvert) { menuEl.hidden = false; menuEl.classList.add('ferme'); menuEl.getBoundingClientRect(); menuEl.classList.remove('ferme'); }
  else { menuEl.classList.add('ferme'); minuterieMenu = setTimeout(() => { menuEl.hidden = true; }, 220); }
}
function aller(h) {
  stopperPas();
  let y = 0;
  if (h === 'villa') y = ANIME ? recit.offsetTop + 1.65 * sceneH * LENT : chap.temoin.getBoundingClientRect().top + scrollY - 90;
  else if (h !== 'haut') { const el = document.getElementById(h); if (!el) return; y = el.getBoundingClientRect().top + scrollY; }
  scrollTo({ top: y, behavior: ANIME ? 'smooth' : 'auto' });
  history.replaceState(null, '', h === 'haut' ? location.pathname + location.search : '#' + h);
}
function initNavigation() {
  boutonMenu.addEventListener('click', () => menu(boutonMenu.getAttribute('aria-expanded') !== 'true'));
  document.addEventListener('click', e => {
    if (!e.target.closest('.menu,.menu-bouton')) menu(false);
    const ouvre = e.target.closest('[data-ouvre="photos"]');
    if (ouvre) { ouvrirGalerie(D.photos[0].id, ouvre); return; }
    const a = e.target.closest('a[href^="#"]');
    if (!a || a.classList.contains('lot')) return;
    e.preventDefault();
    if (a.dataset.demande) choisir('demande', a.dataset.demande);
    menu(false);
    aller(a.getAttribute('href').slice(1));
  });
  motsLi.forEach((li, k) => $('button', li).addEventListener('click', () => {
    if (ANIME) { stopperPas(); scrollTo({ top: recit.offsetTop + (2.775 + .55 * k) * sceneH * LENT, behavior: 'smooth' }); }
    else ouvrirGalerie(D.pieces[k].photos[0]);
  }));
  addEventListener('hashchange', selonAdresse);
}

/* ---------- défilement à pas : du haut de la page à la fin du chantier, un geste = une étape.
   Demandes de David : « La mecanique de slide doit etre beaucoup plus forte et lente » (06/12, 19 h 08), puis « j'ai l'impression que c'est dure » (07/12, 0 h 33).
   La glissade se règle sur ce qui bouge à l'écran, pas sur les pixels de défilement : le profil dit, pour chaque hauteur de page, combien de mouvement est déjà passé.
   Les paliers où rien ne bouge se traversent d'un trait, le changement de place des photos prend presque tout le trajet. */
const pas = { verrou: false, anim: 0, geste: 0, fait: -1, dernier: 0, mini: 0, pic: 0, libre: 0, vers: 0, but: 0, base: 0, t0: 0, file: [] };
let PAS = [], PY = [0, 1], PV = [0, 1];
function mesurerPas() {
  if (!ANIME || !planEl || !chantier) { PAS = []; return; }
  const haut = el => el.getBoundingClientRect().top + scrollY, u = sceneH * LENT, r0 = recit.offsetTop, n = D.pieces.length;
  const p = [0, 1.65, ...D.pieces.map((_, k) => 2.775 + .55 * k), 7.35].map(s => r0 + s * u);
  const yp = haut(planEl);
  p.push(yp);
  if (planEl.offsetHeight > innerHeight + 8) p.push(yp + planEl.offsetHeight - innerHeight);
  const yc = haut(chantier), course = chantier.offsetHeight - innerHeight;
  for (let v = 1; v <= 4; v++) p.push(yc + course * (v - .5) / 4);
  p.push(yc + chantier.offsetHeight);
  PAS = p.map(Math.round).sort((a, b) => a - b).filter((y, i, t) => !i || y - t[i - 1] > 24);
  doc.dataset.pas = PAS.join(',');
  /* profil du récit : [fin du tronçon, en écrans de récit ; part de mouvement]. Un changement de formation = 1 ; un palier = presque rien */
  const t = [[.28, .03], [.55, .08], [1.3, 1], [1.6, .3], [2, .04], [2.6, 1]];
  for (let k = 0; k < n - 1; k++) t.push([2.95 + .55 * k, .035], [3.15 + .55 * k, 1]);
  t.push([2.95 + .55 * (n - 1), .035], [6.9, 1], [7.3, .35], [ECRANS - 1, .5]);
  PY = [0]; PV = [0];
  const bout = () => PY[PY.length - 1];
  const ajouter = (y, part) => { if (y > bout() + .5) { PV.push(PV[PV.length - 1] + part); PY.push(y); } };
  if (r0 > 0) ajouter(r0, r0 / innerHeight);
  t.forEach(([s, part]) => ajouter(r0 + s * u, part));
  /* hors du récit la page défile pour de bon : un écran = 1 ; dans le chantier collé seul le plan change, il n'y a presque rien à parcourir */
  ajouter(yc, (yc - bout()) / innerHeight);
  ajouter(yc + course, .32);
  ajouter(doc.scrollHeight, (doc.scrollHeight - bout()) / innerHeight);
}
function interp(X, Y, x) {
  let i = 1;
  while (i < X.length - 1 && x > X[i]) i++;
  const d = X[i] - X[i - 1];
  return d > 0 ? Y[i - 1] + (Y[i] - Y[i - 1]) * clamp((x - X[i - 1]) / d) : Y[i];
}
function stopperPas() { cancelAnimationFrame(pas.anim); pas.anim = 0; pas.verrou = false; pas.file = []; }
// départ franc mais sans à-coup, vitesse la plus haute au premier tiers, longue arrivée
const elan = t => 1 - Math.pow(1 - Math.pow(t, 1.2), 2.5);
const enVol = now => pas.file.filter(a => now - a.t0 < a.ms).length;
// un geste refait pendant la glissade est suivi : seuls les 300 premiers millièmes y sont sourds, et jamais plus de deux étapes en vol
const occupe = now => pas.verrou && (now - pas.t0 < 300 || enVol(now) > 1);
function tic(now) {
  let v = pas.base, vivant = false;
  for (const a of pas.file) { const t = clamp((now - a.t0) / a.ms); v += a.dv * elan(t); if (t < 1) vivant = true; }
  scrollTo(0, vivant ? interp(PV, PY, v) : pas.vers);
  if (vivant) pas.anim = requestAnimationFrame(tic); else { pas.anim = 0; pas.verrou = false; pas.libre = now; pas.file = []; }
}
/* les glissades s'ajoutent : un deuxième geste ne coupe pas la première, il s'y fond, la vitesse reste continue (dans les deux sens) */
function glisser(y1) {
  const now = performance.now(), v1 = interp(PY, PV, y1);
  if (!pas.verrou) { pas.base = pas.but = interp(PY, PV, scrollY); pas.file = []; }
  const dv = v1 - pas.but, d = Math.abs(dv);
  pas.file.push({ dv, t0: now, ms: d < .2 ? 420 : clamp(860 + 720 * d, 1100, 2000) });
  Object.assign(pas, { verrou: true, vers: y1, but: v1, t0: now });
  if (!pas.anim) pas.anim = requestAnimationFrame(tic);
  demander();
}
function dansLesPas(sens) {
  // au téléphone (et dans toute fenêtre étroite) la page défile sous le doigt, sans étapes
  if (!PAS.length || F || tel) return false;
  const y = scrollY, fin = PAS[PAS.length - 1];
  return y < fin - 2 || (y <= fin + 2 && sens < 0);
}
function pasVers(sens) {
  // pendant une glissade, l'étape suivante se compte depuis sa destination
  const y = pas.verrou ? pas.vers : scrollY, cible = sens > 0 ? PAS.find(q => q > y + 6) : [...PAS].reverse().find(q => q < y - 6);
  if (cible == null) return;
  glisser(cible);
}
function initPas() {
  if (!ANIME) return;
  addEventListener('wheel', e => {
    const now = performance.now(), a = Math.abs(e.deltaY);
    // un nouveau geste : une pause, ou une poussée nette une fois l'élan retombé ; la montée d'un même geste n'en est pas un
    if (now - pas.dernier > 180 || (a > 14 && pas.mini < pas.pic * .6 && a > pas.mini * 2.5)) { pas.geste++; pas.pic = pas.mini = a; }
    else if (a > pas.pic) pas.pic = pas.mini = a;
    else pas.mini = Math.min(pas.mini, a);
    pas.dernier = now;
    if (e.ctrlKey || Math.abs(e.deltaX) > a) return;
    if (F) { pas.fait = pas.geste; return; }
    const sens = Math.sign(e.deltaY);
    if (!sens || !dansLesPas(sens)) return;
    e.preventDefault();
    if (occupe(now) || now - pas.libre < 80) { pas.fait = pas.geste; return; }
    if (pas.fait === pas.geste || a < 2) return;
    pas.fait = pas.geste;
    pasVers(sens);
  }, { passive: false });
  addEventListener('keydown', e => {
    if (e.altKey || e.ctrlKey || e.metaKey || e.defaultPrevented) return;
    const k = e.key, sens = k === 'ArrowDown' || k === 'PageDown' || (k === ' ' && !e.shiftKey) ? 1 : k === 'ArrowUp' || k === 'PageUp' || (k === ' ' && e.shiftKey) ? -1 : 0;
    if (!sens || (e.target.closest && e.target.closest('input,textarea,select,button,a,[role="radio"],dialog'))) return;
    if (!dansLesPas(sens)) return;
    e.preventDefault();
    if (!occupe(performance.now())) pasVers(sens);
  });
  addEventListener('load', () => { mesurer(); demander(); });
}

/* ---------- départ */
function depart() {
  lettres();
  mesurer();
  defile.append(...$$('li', defile).map(li => { const c = li.cloneNode(true); c.setAttribute('aria-hidden', 'true'); return c; }));
  mesurer();
  motFait.textContent = D.pieces[0].fait;
  initSegments(); initPlan(); initFeuille(); initAnneau(); initNavigation(); initPas(); majMessage();
  if ('IntersectionObserver' in window && ANIME) {
    const vu = new IntersectionObserver(es => es.forEach(e => { if (e.isIntersecting) { e.target.classList.add('vu'); vu.unobserve(e.target); } }), { threshold: .18 });
    $$('[data-vu]').forEach(el => vu.observe(el));
    new IntersectionObserver(es => { recitVu = es[0].isIntersecting; if (recitVu) demander(); }).observe(recit);
  } else $$('[data-vu]').forEach(el => el.classList.add('vu'));
  addEventListener('scroll', demander, { passive: true });
  let attente = 0;
  addEventListener('resize', () => { cancelAnimationFrame(attente); attente = requestAnimationFrame(() => { mesurer(); $$('.segments').forEach(g => placerPouce(g, true)); demander(); }); });
  if (document.fonts && document.fonts.ready) document.fonts.ready.then(() => { mesurer(); $$('.segments').forEach(g => placerPouce(g, true)); demander(); });
  demander();
  const profond = selonAdresse();
  if (!profond && location.hash.length > 1) aller(location.hash.slice(1));
}
if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', depart); else depart();
})();
