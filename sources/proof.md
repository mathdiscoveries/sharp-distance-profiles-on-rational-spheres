# Distance profiles for rational spheres in height windows


## Theorem and notation

Fix integers $d,N\ge1$. The unit sphere $S^d\subset\mathbb R^{d+1}$ has chord distance $|x-y|$ (Euclidean norm) and surface probability $\sigma$. For spatial vectors $z,z'$ and real heights $h,k$, put $B((z,h),(z',k))=hk-z\cdot z'$. Let $V$ consist of integral $v=(z,h)$ with $|z|=h>0$ and gcd of all entries one. Write $h_v=h$ and $\xi_v=z/h$. Signs and coordinate order matter. Fix $A\subseteq(\mathbb Z/N\mathbb Z)^{d+2}$ meeting the reduction of $V$. A vector in $V$ is allowed if its residue lies in $A$. For real $0\le L<T$ put $\beta=L/T$ and $D_{L,T}(x)=\inf_{w\text{ allowed},\, L\le h_w\le T}|x-\xi_w|$ for $x\in S^d$. The covering radius is its supremum over $x$. Empty infima are $+\infty$.

Let $\mathcal G=SO^+(d+1,1)$ be the real determinant-one group preserving $B$ and the future cone ($B(v,v)=0$, positive height). Its subgroup $\Gamma$ consists of integral matrices congruent to the identity modulo $N$. Index the $\Gamma$-orbits on $V$ by $i$, writing $i(v)$ for the orbit of $v$, $\varepsilon_i$ for its allowance indicator and $c_i=\lim_{X\to\infty}X^{-d}\#\{v\in i:h_v\le X\}$ when defined. All centers $v\in V$ are used, regardless of permission or height. A positive integer occurs at $v$ if it equals $B(v,w)$ for some allowed $w$ of any height. List the distinct such integers in increasing order as $b_{i(v),n}$, $n=1,2,\ldots$, and put $a_{i,n}=\sqrt{2b_{i,n}}$.

For $0<\beta<1$ let $E_{i,\beta}=\bigcup_n[a_{i,n},a_{i,n}/\sqrt\beta]$ and let $E_{i,0}=[a_{i,1},\infty)$. For $e\in\{0,1\}$ and $r\ge0$, $f_{i,\beta,e}(r)$ is distance on the real line from $r$ to $E_{i,\beta}$ with $0$ adjoined exactly if $e=1$. Write $\mathbf1$ for an indicator. Subscripts $v,L,T$ on $f,V$ stand for $i(v),\beta,\varepsilon_{i(v)}\mathbf1_{L\le h_v\le T}$. Define
$$
 M_{L,T}(x)=\sup_{v\in V}\frac{f_{v,L,T}(\sqrt{h_vT}\,|x-\xi_v|)}{\sqrt{h_vT}}.
$$
With $\kappa_d$ the Euclidean unit $d$-ball volume divided by the area of $S^d$, for real $s\ge0$, $p>0$ and $0\le\lambda\le\infty$ put
$$
 V_{i,\beta,e}(s)=d\kappa_d\int_{\{r\ge0:f_{i,\beta,e}(r)>s\}}r^{d-1}dr,\qquad
 J_{i,\beta,e}(p)=d\kappa_d\int_0^\infty r^{d-1}f_{i,\beta,e}(r)^p\,dr,
$$
$$
 K(\beta,\lambda)=2d\sum_i c_i\int_0^\infty s^{d-1} V_{i,\beta,\varepsilon_i\mathbf1_{s^2\ge\lambda}}(s)\,ds .
$$
The indicator vanishes for $\lambda=\infty$. For a fixed fraction $0\le\alpha<1$, set $K_0=K(0,0)$ and $K_\alpha=K(\alpha,\infty)$ if $\alpha>0$.

For $g\Gamma$ drawn with invariant probability on $\mathcal G/\Gamma$, write $(z,k)=gw$, $U=(k+z_{d+1})/2$, $W=(k-z_{d+1})/2$ and let $Y_\alpha$ be the infimum of $2\sqrt{W/U}$ over allowed $w$ with $U>0$ and $\alpha\le U\le1$. Expectations use this probability for $Y_\alpha$ and $\sigma$ for $TD_{L,T}$. The tail level $t$ is real, height sums range over $v\in V$, $\log$ is natural, $C$ denotes a uniform bound and $C_{\alpha,p}$ denotes a constant independent of $T$ for the fixed data and moment order.

In dimension two the legs are the three spatial entries. The coordinate poles are the signed coordinate unit vectors. In the power-of-two case take $N=2^j$ for each fixed integer $j\ge3$. The two even legs are taken in either order, residues are modulo $2^j$, and $e$ in the factorization of $n$ is its nonnegative integer exponent of two. Integer squares may include zero.

The orbit set is finite, all $c_i$ exist and are positive, and the lists above are infinite. Fix $0<\rho<1$. The following estimates for real $T\to\infty$ hold uniformly for $0\le L\le\rho T$, with constants allowed to depend on $d,N,A,\rho$.

1. On $S^d$ one has $0\le D_{L,T}-M_{L,T}\le C/T$. For each fixed $0\le\alpha\le\rho$ the uniform error at $L=\alpha T$ is not $o(T^{-1})$. The covering radius is
$$
 T^{-1/2}\max_{v\in V}h_v^{-1/2}\max_{r\ge0} f_{v,L,T}(r)+O(T^{-1}).
$$

2. Uniformly for $t\ge1$,
$$
 \sigma\{TD_{L,T}>t\}=
 \sum_{h_v\le T}(h_vT)^{-d/2}V_{v,L,T}(t\sqrt{h_v/T})+O(t^{-d-1}).
$$
For $t\to\infty$, $t=o(\sqrt T)$ this is $t^{-d}(K(L/T,Lt^2/T)+o(1))$.
With $\alpha_*=\min_{i,n} b_{i,n}/b_{i,n+1}>0$, $K_\alpha$ is constant on $(0,\alpha_*]$, strictly increasing on $[\alpha_*,1)$, unbounded as $\alpha\uparrow1$ and greater than $K_0$ for every $\alpha>0$.

3. For every fixed $0\le\alpha<1$, $TD_{\alpha T,T}$ converges in law to $Y_\alpha$, finite almost surely. For $0<p<d$ its $p$-th moment converges to $\mathbb E Y_\alpha^p$. At $p=d$ the moment is
$$
 (dK_\alpha/2)\log T+C_{\alpha,d}+o(1).
$$
For $p>d$ the moment is asymptotic to
$$
 T^{(p-d)/2}\sum_{v\in V} h_v^{-(d+p)/2}
 J_{i(v),\alpha,e_v^\alpha}(p),\qquad
 e_v^\alpha=\varepsilon_{i(v)}{\bf1}_{\alpha=0}.
$$
For $d<p<d+1$ the difference from this expression is $C_{\alpha,p}+o(1)$, with finite constants in both expansions.

4. Let $d=2$, $j\ge3$ integral, and allow exactly the vectors having no spatial coordinate divisible by $2^j$. Denote the residues of the two even legs of $v$ by $a,b$ modulo $2^j$, and put $m=2^{j-1}$. A positive integer $n=2^e u$, $u$ odd, occurs at $v$ exactly when $u$ is a sum of two integer squares and the corresponding condition in the table holds.

| Exponent | Condition |
|---|---|
| $e\le 2j-4$ | none further |
| $e=2j-3$ | $(a,b)\notin\{(0,0),(m,m)\}$ |
| $e=2j-2$ | $a\ne m,\ b\ne m$ |
| $e\ge 2j-1$ | $a\ne0,\ b\ne0$ |

Here $\alpha_*=1/2$. For $q=2^{j-2}$ and $G=\sum_{\ell\ge0}(-1)^\ell/(2\ell+1)^2$,
$$
 K_0=\frac{1+1/q-1/(2q^2)}{4G},\qquad
 K_\alpha=\frac1{2G}\quad(0<\alpha\le1/2).
$$
In particular $K_0=11/(32G)$ for $j=3$. Uniformly in the indicated windows, for all sufficiently large $T$ precisely the six coordinate poles maximize distance. Their distance is $\sqrt{2/H_j(T)}$, where $H_j(T)$ is the largest positive integer $k\le T$ with
$2k-1=A_1^2+A_2^2$ for integers $A_1,A_2$ such that $2^j$ divides none of $A_1,A_2,k-1$.

## Proof

Use $N_i(X)=\#\{v\in i:h_v\le X\}$, and abbreviate the current indicator at $v$ to $e_v$. An estimate for fixed $\alpha$ uses any $\rho<1$ with $\rho\ge\alpha$ and $\rho>0$. In moment estimates the order $p$ is fixed. All arguments below are analytic or algebraic. The numerical checks at the end are separate diagnostics.

To prove part 1 we replace a real point in a prescribed pairing layer by an integral point of that same layer. For part 2 the superlevel sets of the individual profiles become disjoint at large thresholds. Part 3 uses spherical averages only at fixed thresholds. To integrate out to growing thresholds we subtract the sum in part 2, leaving an integrable error precisely in the range needed for the additive constants. The orbit count and its logarithmically weighted form are proved together in Lemmas 7–9.

## Lattice geometry

**Lemma 1.** In fixed dimension, Euclidean lattices of covolume at most $D$ and minimum length at least $\eta>0$ have bases of bounded length depending only on these bounds and the dimension. There are finitely many integral positive definite unimodular lattices of each rank up to isometry.

**Proof.** A ball of volume greater than $D$ contains two distinct points congruent modulo the lattice, by integrating its multiplicity over a fundamental parallelepiped. This bounds the shortest length $\ell$ above. A shortest vector is primitive, hence extends to a basis by integer elementary operations. Orthogonal projection along it gives a lattice of covolume at most $D/\eta$ whose minimum is at least $\sqrt3\,\ell/2$, since a lift can be chosen with axial component at most $\ell/2$ in absolute value. Induct on the dimension and lift the bounded basis by this rule. In the integral unimodular case $D=\eta=1$ suffice, and the Gram matrix in such a basis takes only finitely many values. $\square$

**Lemma 2.** There are finitely many $\Gamma$-orbits, each infinite. Each positive pairing list satisfies $b_{i,n+1}/b_{i,n}\to1$. For $\beta\le\rho$ all profiles vanish on $[R,\infty)$, are bounded by $R$ and have uniformly bounded numbers of linear pieces, with slopes $\pm1$ wherever positive away from breakpoints. Here and below $R$ may be enlarged.

**Proof.** Choose an integral $y$ with $B(v,y)=1$ by primitivity. Addition of a multiple of $v$ makes $B(y,y)$ either zero or one. Write $a=B(y,y)$ after this adjustment. The projection of $w$ onto the plane is
$$
 (B(y,w)-a B(v,w))v+B(v,w)y .
$$
Thus it is integral on the ambient lattice. The plane has determinant $-1$ and signature $(1,1)$, and the lattice is its orthogonal direct sum with the integral perpendicular. Its complement is negative definite unimodular. Lemma 1 gives finitely many possibilities, and matching decompositions gives integral isometries taking the distinguished vectors to one another. Such maps preserve the future cone. Determinant and congruence conditions cost finite index. This argument also applies at any multiple of $N$.

For a null $u$ and $z\perp_B u$ use
$$
 \tau_{u,z}(w)=w+B(u,w)z-
 (B(z,w)+B(z,z)B(u,w)/2)u .
$$
In the norm expansion the linear and quadratic terms $2B(u,w)B(z,w)+B(u,w)^2B(z,z)$ cancel the terms from the last multiple of $u$. Polarization gives preservation of $B$, and replacing $z$ by $t z$ gives a path from the identity. The inverse is $\tau_{u,-z}$. For $u\in V$ and $z\in 2N\mathbb Z^{d+2}$ this map is in $\Gamma$. Take $u$ distinct from $w\in V$ and choose integral $\ell\perp_B u$ of negative norm by the splitting. Then $\tau_{u,2Nk\ell}w$ is an unbounded quadratic sequence, since $B(u,w)>0$. This proves infinitude, so there is an allowed $w\ne v$. Choosing $u$ distinct from both (there are at least four coordinate poles), $B(v,\tau_{u,2Nk\ell}w)$ has positive quadratic coefficient $-2N^2B(\ell,\ell)B(u,w)B(v,u)$. This eventually increasing sequence has successive ratios tending to one. Each large consecutive pair of the full list is bracketed by consecutive values of this subsequence. The list is orbit invariant since $\Gamma$ preserves permission.

Consequently the reciprocal ratios have a positive attained minimum, and beyond a common index the successive intervals overlap for every $0<\beta\le\rho$. All gaps occur before a fixed $R$, which also bounds the first endpoints. Distance to the resulting finite union of intervals and a ray, possibly with zero adjoined, has the asserted properties and is 1-Lipschitz. $\square$

Let $\mathbb H=\{Z:B(Z,Z)=1,\ Z_{\rm time}>0\}$ with metric $-B$ on tangent spaces, and $o=(0,1)$ in space-time notation. Write $H_Z(v)=B(Z,v)$. An orthogonal spatial rotation followed by a boost in one space-time plane takes $Z$ to $o$. Thus $H_Z(v)$ is the height in this frame.

**Lemma 3.** For every $Z$ there is $v\in V$ with $H_Z(v)\le C_d$. For every sufficiently large $X$ and every $x\in S^d$ there is $v$ with
$$
 h_v\le X,\qquad |x-\xi_v|\ll_d(h_v X)^{-1/2}.
$$
For every $Z$, $\#\{v:H_Z(v)\le X\}\ll_d 1+X^d$.

**Proof.** For distinct primitive future null vectors,
$$
 |\xi_v-\xi_w|^2=\frac{2B(v,w)}{h_vh_w},\qquad B(v,w)\in\mathbb Z_{\ge1}.
 \tag{1}
$$
Indeed equality of directions would give the same primitive vector by clearing denominators, and expanding the chord square gives the identity and positivity. The same identity holds with directions and heights in the $Z$ frame, since the pairing is unchanged. Directions at heights $\le X$ are separated by at least $\sqrt2/X$, giving the count by disjoint spherical caps of radius $\min(1/2,1/(2X))$ (their areas are bounded below by a constant times radius to power $d$, by polar coordinates). Also $H_Z(v)H_Z(w)\ge1/2$.

For any fixed $\eta>0$, the region where every $H_Z(v)\ge\eta$ is compact modulo $\Gamma$. In fact
$$
 Q_Z(w)=2B(Z,w)^2-B(w,w)
$$
is the squared Euclidean norm in the $Z$ frame and has determinant one. On nonzero integer vectors it is at least $\min(1,2\eta^2)$, since it dominates $|B(w,w)|$ and all integral null vectors are signed multiples of primitive ones. By Lemma 1 there is a bounded basis in this norm. In that basis the entries of $B$ are bounded integers by Cauchy-Schwarz in the frame. Fix a reference basis for each resulting matrix. The integral isometry from a reference basis to the chosen one can be made future preserving by simultaneous negation. Its inverse carries $Z$ into a bounded set, since the pairings with the reference basis are bounded. Finite index now suffices, and the region is closed. This also proves compactness modulo every finite index subgroup. On a compact set the height of a fixed pole is bounded. For $\eta=1$ we may use the compact representatives for the entire integral future-preserving group, independently of $N$. Transporting a pole back from these representatives proves the first assertion on the indicated region, and off it some height is already less than one.

Take $Z=(x\sinh t,\cosh t)$ and $e^t=X/C_d$. Then
$$
 H_Z(v)=h_v(e^{-t}+\tfrac12\sinh t\,|x-\xi_v|^2).
$$
The first assertion therefore gives $h_v\le C_de^t=X$, and for $X\ge2C_d$ it gives $|x-\xi_v|^2\le 2C_d/(h_v\sinh t)\ll_d 1/(h_vX)$. $\square$

## Uniform approximation

**Lemma 4.** Fix $v=(p,h)$, $\xi=p/h$ and a positive pairing $b$ occurring with an allowed vector. In $\xi^\perp\subset\mathbb R^{d+1}$ use the parameter $u=(q-(q\cdot\xi)\xi)/b$ for $w=(q,k)$ with $B(v,w)=b$. The real null layer is parametrized by all $u$, with
$$
 k=\frac{b}{2h}(1+h^2|u|^2),\quad q=(k-b/h)\xi+bu,\quad
 |\xi_w-\xi|=\frac2{\sqrt{1+h^2|u|^2}},
$$

$$
 |\xi_w-\xi_{w'}|=\frac{2h|u-u'|}
 {\sqrt{1+h^2|u|^2}\sqrt{1+h^2|u'|^2}} .
 \tag{2}
$$
The allowed primitive parameters contain a translate of a lattice of covering radius at most a common $P\ge1$.

**Proof.** The pairing fixes $q\cdot\xi=k-b/h$. Substituting into $|q|^2=k^2$ and taking scalar products gives (2). The map $\tau_{v,2N\ell}$ with integral $\ell\perp_B v$ translates $u$ by $2N$ times the spatial projection of $\ell$ onto $\xi^\perp$. This projection has kernel $\mathbb Z v$ on the integral perpendicular and squared norm $-B(\ell,\ell)$, since the axial component equals the time component. By the splitting of Lemma 2 the quotient is the definite complement there. Hence the projected lattice has full rank $d$. One may take $P$ to bound half the sum of lengths in a basis after scaling by $2N$, by rounding all basis coordinates. There are only finitely many isometry classes to consider. Starting at one allowed witness and applying the indicated maps realizes this whole translated lattice, since every map fixes $v$ and is unimodular and congruent to the identity. $\square$

**Lemma 5.** For $T$ sufficiently large the windows are nonempty and
$0\le D_{L,T}-M_{L,T}\ll 1/T$. The asserted covering radius formula follows.

**Proof.** For any competitor $w\ne v$, (1) makes its scaled radial distance from $\xi_v$ equal to $\sqrt{2B(v,w)T/h_w}\in E_{i(v),\beta}$. The competitor $v$ itself is available exactly when $e_v=1$. The reverse triangle inequality gives the lower bound for each $v$.

For the other bound write
$$
 U_b(k)=\sqrt{2k/(bh)-1/h^2}
$$
for the parameter norm at height $k$. For $b$ in any fixed finite set and fixed $0<\gamma<1$, uniformly for $h\ge1$ and $T$ large, the two norms at $\gamma T,T$ are comparable to $\sqrt{T/h}$, and their difference is $\gg\sqrt{T/h}$. This follows by factoring out $\sqrt{T/h}$, leaving $\sqrt{2(k/T)/b-1/(hT)}$. Whenever the difference is at least $4P$, any target with norm between the two can be moved along its ray into the interval shortened by $P$ at both ends and then rounded by Lemma 4. The displacement is at most $2P$. The triangle inequality for norms leaves the rounded point inside the original interval. In (2) the numerator is at most $4hP$ and the denominator is $\gg hT$ because both norms are $\gg\sqrt{T/h}$. This gives the chord error $\ll 1/T$, including when the prescribed height is an endpoint.

First use only the finitely many least pairings and $\gamma=\rho$. Choose $\epsilon>0$ small enough that for $h\le\epsilon T$ the difference is at least $4P$. This alone ensures a point in $[\rho T,T]$ at distance $O((hT)^{-1/2})$ from such a center. Apply Lemma 3 at $X=\epsilon T$ to find $v$ with $h\le\epsilon T$ and
$y=\sqrt{hT}|x-\xi_v|\le C_\epsilon$.
Choose a closest radial target $r$ to $y$ for this profile. If it is zero the center gives the bound. Otherwise $r\le C_\epsilon+R=:F$, and $r$ belongs to a pairing interval with $2b\le F^2$. At $\beta=0$ use the first pairing for the whole ray. The prescribed real height $k=2bT/r^2$ is in $[L,T]$ and at least $2T/F^2$. Thus the bound $F$ for this second set of pairings was obtained using just the first height cutoff.

Now take $\gamma=\max(\rho',\beta)$ where $\rho'=\min(1/2,1/F^2)$. The width estimate holds uniformly by using the largest possible $\gamma$, which is less than one, and the norm lower bound uses $\rho'$. Choose $0<\delta\le\epsilon$ so the width is at least $4P$ for $h\le\delta T$ for this enlarged finite set of pairings. In this case prescribe the direction along the meridian from $\xi_v$ through $x$ (any meridian at the pole) at chord radius $r/\sqrt{hT}$. It is realized by a parameter of norm $U_b(k)$ on that ray. The meridian chord to $x$ equals
$$
 |r-y|/\sqrt{hT}+O_F((hT)^{-3/2}),
$$
by expanding $2\arcsin(z/2)$ for the two chord radii and converting the angular difference back to a chord. Rounding as above gives the bound since $|r-y|/\sqrt{hT}\le M_{L,T}(x)$. If $\delta T<h\le\epsilon T$ the point from the first choice of $\epsilon$ and $x$ are both within $O(1/T)$ of $\xi_v$. All choices were uniform in $L$.

Each profile maximum is realized on the sphere for large $T$, since $2\sqrt{hT}\ge R$. The maximum over centers exists since $R/\sqrt h\to0$ and a fixed pole contributes a positive scaled maximum at least $a_{i,1}/2$. Taking suprema proves the formula. $\square$

**Lemma 6.** For each fixed $\alpha<1$, $\alpha\ge0$, the uniform error for $L=\alpha T$ cannot be $o(T^{-1})$.

**Proof.** Let $v$ be the last positive coordinate pole, $b$ its least pairing and $a=\sqrt{2b}$. Take $T\to\infty$ with $\sqrt{2bT-b^2}\in\mathbb Z+1/2$, and $x$ on the positive first-coordinate meridian at radius $a/\sqrt T-C_0/T$ from this pole. For any fixed $C_0>0$ the contribution from $v$ is $C_0/T$ for large $T$, even if the pole is available. Any other center of height $h$ contributing positively satisfies
$$
 \sqrt{2/h}\le a/\sqrt T+R/\sqrt{hT}
$$
by (1). Multiplying by $\sqrt h$ gives $a\sqrt{h/T}\ge\sqrt2-R/\sqrt T\ge1/\sqrt2$ for large $T$. Thus $h\ge cT$ with $c=1/(2a^2)$ independent of $C_0$, and its contribution is at most $R/(\sqrt c\,T)$. Fix $C_0>R/\sqrt c$. Then $M=C_0/T$.

Suppose even along a subsequence that $D-M=o(1/T)$ there. A nearest point has distance $(C_0+o(1))/T$ from $x$, whereas the pole is at distance $\sim a/\sqrt T$, so the nearest point is distinct from it. Its radius from the pole is between $a/\sqrt T$ and $a/\sqrt T+o(1/T)$ by (1) and the triangle inequality. With pairing $b'$ and height $k$, squaring gives
$$
 b\le b'\le b'T/k=b+o(T^{-1/2}).
$$
Integrality forces $b'=b$, and $0\le T-k=k\,o(T^{-1/2})=o(\sqrt T)$. Its axial coordinate is $k-b$. Its spatial coordinates transverse to the meridian plane are $O(1)$ since the distance to $x$ is $O(1/T)$ and $k\le T$. The first coordinate is positive for large $T$ by proximity to $x$. It is therefore
$\sqrt{2bk-b^2-O(1)}=\sqrt{2bT-b^2}+o(1)$, contradicting integrality. $\square$

## Orbit counts, including the constant after logarithmic weighting

We give the continuation argument for the particular series in use. Only a neighborhood of each point of the line $\Re s=d$ is needed. We also give the Tauberian argument, so that no growth estimate on that line is required.

**Lemma 7.** Let $\Delta_0$ be the subgroup of $\Gamma$ congruent to the identity modulo $3$. The connected manifold $M=\Delta_0\backslash\mathbb H$ has finite volume. Outside a compact region it consists of finitely many disjoint ends, one per $\Delta_0$-orbit in $V$, each of the form
$$
 (F_v\times(Y,\infty),\,y^{-2}(ds_{F_v}^2+dy^2)),\qquad y=H_Z(v)^{-1},
$$
with $F_v$ a compact flat manifold. On $M$ there is a constant $C$ such that for smooth compactly supported $u$,
$$
 \|u-\langle u\rangle_M\|_2^2\le C\int_M|\nabla u|^2,\qquad
 \langle u\rangle_M=\operatorname{vol}(M)^{-1}\int_M u .
 \tag{3}
$$

**Proof.** This subgroup has finite index and is torsion free. Indeed, a nonidentity element of prime order $p$ would have form $I+3^aD$, $a\ge1$, $D\not\equiv0\bmod 3$. Expanding the $p$-th power modulo $3^{a+1}$ gives $pD\equiv0\bmod3$, forcing $p=3$. Then the linear term is divisible by $3^{a+1}$ but has an entry indivisible by $3^{a+2}$, while all higher terms vanish modulo $3^{a+2}$. Every nontrivial finite cyclic group contains an element of prime order. The action is proper since isometries taking one point of a compact set to another lie in a compact set of matrices (use bounded boosts to and from $o$ and the compact rotation group), and the matrices here are integral. Point stabilizers are consequently trivial.

For each representative $v$ choose real null $u$ with $B(v,u)=1$. Identify the common perpendicular with Euclidean $\mathbb R^d$ by $-B$. The coordinates
$$
 Z=y^{-1}\big(u+X+\tfrac12(y^2+|X|^2)v\big)
$$
parametrize $\mathbb H$, with metric $y^{-2}(dX^2+dy^2)$ by differentiation. The stabilizer of $v$ preserves $y$ and acts by Euclidean motions on $X$, independent of $y$ by the formula and projection to the common perpendicular. In fact the action on $X$ is the projection of $g u+gX$ onto the common perpendicular for $g v=v$, with orthogonal linear part since the omitted $v$ component of $gX$ is null and orthogonal to that perpendicular. For $\ell\in v^{\perp_B}\cap\mathbb Z^{d+2}$ the element $\tau_{v,6N\ell}$ acts by translation by $6N$ times the projection of $\ell$. Projection identifies the quotient by $\mathbb Z v$ with a full lattice as in Lemma 4. On a fixed slice $y$ the action is free and proper by the result upstairs and the presence of these translations makes the quotient $F_v$ compact. For $Y>2$ the regions $H_Z(v)<1/Y$ are pairwise disjoint by Lemma 3, and the complement is compact modulo $\Delta_0$ by the same lemma. Lemma 2 supplies finiteness of the ends. These regions are locally finite upstairs because on compact subsets $H_Z(v)\gg h_v$. If two points of a single such region are identified, disjointness forces the identifying map to fix its defining $v$, so exactly the described slice quotient occurs. The volume density there is $y^{-d-1}\,dy\,dX$, integrable at infinity.

Here are details of (3). Truncate at a common larger height, retaining a collar of each end. The compact piece is connected by retraction along the ends. On this piece $K$ there is a constant $a$ depending on $u$ for which $\int_K|u-a|^2\ll\int_K|\nabla u|^2$. Indeed cover by finitely many coordinate boxes, using half boxes at the boundary and bounded metric comparisons. On an interval of length $\ell$ the integral of squared deviation from the average is bounded by $\ell^2$ times the integral of squared derivative by Cauchy-Schwarz. Successive coordinate averaging and the triangle inequality give the box estimate. Differences of averages on overlapping boxes are bounded in square by a constant times the sum of the two squared deviations integrated there, by averaging on the intersection of positive volume. A finite connected chain argument allows one box average for $a$.

Use $t=\log(y/y_0)$ beyond the truncation $y_0$, with a fixed collar $-b<t<0$ inside $K$. For $f=u-a$, integration by parts and $2|ff'|\le (d/2)|f|^2+(2/d)|f'|^2$ give on each ray
$$
 \int_0^\infty |f|^2 e^{-dt}dt
 \le (2/d)|f(0)|^2+(4/d^2)\int_0^\infty |f'|^2 e^{-dt}dt.
$$
The trace squared at zero is bounded by a constant times $\int_{-b}^0(|f|^2+|f'|^2)dt$ by the fundamental theorem of calculus and averaging. Integrate on $F_v$, using the density $y_0^{-d}e^{-dt}$ and $|f'|\le|\nabla u|$. The global average minimizes squared deviation, proving (3). $\square$

**Lemma 8.** For each orbit $i$, $Z_i(s)=\sum_{v\in i}h_v^{-s}$ is holomorphic for $\Re s>d$ and continues meromorphically across each point of $\Re s=d$, with a simple pole of positive residue at $d$ and no other singularity on that line. Integral future-preserving isometries taking one orbit to another preserve this residue.

**Proof.** It suffices to work with a $\Delta_0$-orbit $I$, since the index is finite and all these congruence groups are normalized by the indicated isometries. On $\mathbb H$ set
$$
 E(Z,s)=\sum_{v\in I} H_Z(v)^{-s},\qquad \lambda=s(d-s),\quad \mathcal L=-\operatorname{div}\nabla .
$$
Write $Z_I(s)=\sum_{v\in I}h_v^{-s}$. On compact sets the heights are comparable with $h_v$, by bounded boosts. Lemma 3 gives absolute locally uniform convergence for $\Re s>d$, also after any fixed number of spatial differentiations in local coordinates since the derivatives of $H_Z(v)$ there are $O(h_v)$. The function descends to $M$. Each summand is $y^s$ in its own coordinates, so $\mathcal L E=\lambda E$ by $\mathcal L y^s=-y^{d+1}\partial_y(y^{1-d}\partial_y y^s)$.

In the end corresponding to $I$ set $P(Z,s)=\chi(y)y^s$ where $\chi$ is smooth, zero near the lower end and one for large $y$. Extend by zero elsewhere. Then
$F(s)=(\mathcal L-\lambda)P$ is entire with common compact support as a function valued in $L^2(M)$. For $\Re s>d$, $E-P$ and its gradient are square integrable. Indeed at height $y$ in any end with distinguished vector $v_0$, all the other heights are at least $y/2$ by (1) in that frame. Dyadic summation using Lemma 3 bounds the terms other than $v_0$ together by $O_s(y^{d-\Re s})$. The same bound holds for their gradients because $|\nabla\log H_Z(v)|=1$. Here $\log H_Z(v)=-\log y$ in the coordinates made from $v$, which proves the gradient identity. The distinguished term is removed exactly when present high in that end. In particular no assertion about cancellation in the infinite series is needed for the square integrability.

Let $\mathcal H$ be the Hilbert completion of smooth compactly supported functions for $\|u\|_2^2+\|\nabla u\|_2^2$ as squared norm. The $L^2$ limit of the functions determines the gradient limit in this completion. If functions tend to zero in $L^2$ and their gradients converge in $L^2$, testing against compactly supported smooth vector fields and integrating by parts shows the gradient limit is zero. Thus we can regard $\mathcal H$ as a space of $L^2$ functions. Both constants and $E-P$ belong to it by smooth truncation in $\log y$ with bounded derivative, since the extra derivative term has norm bounded by a constant times the $L^2$ norm on a receding tail. On the closed mean-zero subspace $\mathcal H_0$ the gradient norm is equivalent by (3). The form
$$
 a_\lambda(u,w)=\int_M \nabla u\cdot\overline{\nabla w}-\lambda\int_M u\bar w
$$
has a bounded inverse in the following sense. Near $\lambda=0$, or whenever $\lambda$ is nonreal or negative real, each bounded conjugate-linear functional of $w\in\mathcal H_0$ is $a_\lambda(u,w)$ for a unique $u\in\mathcal H_0$, depending holomorphically on $\lambda$ for a fixed functional. Indeed near zero use (3) to bound the real part below on the diagonal by half the squared gradient norm. Otherwise rotate the form by a complex scalar of modulus one making both $1$ and $-\lambda$ have positive real parts after rotation. In the second case one can rotate by minus half the principal argument of $-\lambda$. In either case let $A_\lambda$ represent the form in the gradient inner product, linear in its first argument. Then
$$
 \|A_\lambda u\|_{\mathcal H_0}\|u\|_{\mathcal H_0}
 \ge |a_\lambda(u,u)|\ge c_\lambda\|u\|_{\mathcal H_0}^2
$$
with the gradient norm and $c_\lambda>0$. Thus a Cauchy sequence of images has Cauchy preimages, the range is closed, and a vector orthogonal to the range must be zero by testing on itself. Here Hilbert space representation of a functional follows by taking a vector perpendicular to its closed kernel and scaling (the nearest point to a vector in a closed subspace exists by the parallelogram identity applied to a minimizing sequence). The operator $A_\lambda$ is affine in $\lambda$. At an invertible value $\lambda_0$, factor out $A_{\lambda_0}$ and invert the remaining identity plus a small operator by its norm convergent geometric series. This proves holomorphy, also for a holomorphically varying functional.

Write $R_\lambda F$ for this solution with functional $\int F\bar w$. Integration by parts against smooth compactly supported $w$ gives $a_\lambda(E-P,w)=-\int_M F\bar w$. By density this holds for all $w\in\mathcal H$, giving
$$
 E=P+\frac{\langle F(s)\rangle_M}{\lambda}-R_\lambda F(s),
 \tag{4}
$$
where the middle numerator denotes the spatial average. Indeed testing by $1$ gives the constant component and testing by $\mathcal H_0$ gives the last term. For $\Re s>d$ the eigenvalue is negative real or nonreal. At $s=d+i\tau$ it is $\tau^2-id\tau$, so (4) gives the required continuation in local $L^2$, with possible pole only at $d$. There
$$
 \int_M F(d)= -\operatorname{vol}(F_v)
 \left[y^{1-d}\partial_y(\chi(y)y^d)\right]_{\rm bottom}^{\infty}
 =-d\operatorname{vol}(F_v).
$$
Since $\lambda'(d)=-d$, the residue is the constant $\operatorname{vol}(F_v)/\operatorname{vol}(M)>0$.

Point evaluation requires a further argument because (4) continues a local $L^2$ function. Fix $s_0$ on the line. Take a ball about $o$ projecting injectively to $M$, possible by freeness and properness. Choose a smooth nonnegative radial bump $\eta$ of integral one in the ball. For a fixed height-one pole $v_*$ and $\Re s>d$ we have
$$
 \int_M\eta E(\cdot,s)=A_\eta(s) Z_I(s),\qquad
 A_\eta(s)=\int_{\mathbb H}\eta(Z)H_Z(v_*)^{-s}\,dZ ,
$$
where on the right we use just the lift in the ball and hyperbolic volume. Indeed $v/h_v$ is a rotation of $v_*$, and changing variables by that rotation in the individual integral leaves the bump unchanged. Absolute convergence permits summation. The left side continues by (4), since integration against the bump is a bounded functional on local $L^2$ over its support. The entire factor $A_\eta$ tends to one locally uniformly as the support shrinks to $o$ because $\log H_Z(v_*)\to0$. It can therefore be chosen nonvanishing near $s_0$. This gives scalar continuation from (4). At $s_0=d$ the factor equals one at $d$. Indeed the angular average of $H_Z(v_*)^{-d}$ about $o$ is harmonic by rotation averaging, and any smooth radial harmonic function there is constant, since $(\sinh^d r\,f'(r))'=0$ in geodesic radius $r$ (the metric is $dr^2+\sinh^2 r\,ds_{S^d}^2$ from $Z=(\xi\sinh r,\cosh r)$). Its value at $o$ is one. Thus division by $A_\eta$ leaves the scalar residue exactly $\operatorname{vol}(F_v)/\operatorname{vol}(M)$. The local continuations agree on overlaps by uniqueness from the right half plane (take disks centered on the line). The end area $\operatorname{vol}(F_v)$ is preserved by an integral future-preserving isometry, which identifies the stabilizers by conjugation and preserves the coordinate $y$ under simultaneous transport of $Z,v$. Summing over $I$ proves the lemma. $\square$

**Lemma 9.** For each $i$, $c_i=\operatorname{Res}_{s=d} Z_i(s)/d$ and there is a finite $B_i$ with
$$
 \sum_{v\in i,\ h_v\le X}h_v^{-d}=d c_i\log X+B_i+o(1).
 \tag{5}
$$

**Proof.** We first prove the needed Laplace transform assertion. Let $f$ be bounded, piecewise continuous on compact subintervals of $[0,\infty)$, $|f|\le M_0$. Suppose $g(z)=\int_0^\infty f(t)e^{-zt}dt$ for $\Re z>0$ extends holomorphically past every point of the imaginary axis. Then $\int_0^x f(t)dt\to g(0)$. Write $g_x$ for the transform stopped at $x$. Fix $R_0>0$ and use the right semicircle $|z|=R_0$ and a path just to the left of the imaginary segment joining its endpoints, in the domain of continuation, enclosing zero. Such a path exists by compactness and can be a thin half ellipse. Apply the Cauchy formula to
$$
 (g(z)-g_x(z))e^{xz}(1+z^2/R_0^2)
$$
at zero. On the right arc $|(g-g_x)e^{xz}|\le M_0/\Re z$, while $|1+z^2/R_0^2|=2|\Re z|/R_0$. The arc therefore contributes at most $M_0/R_0$ including the Cauchy factor $1/(2\pi iz)$. On the left path the $g$ term tends to zero by dominated convergence for fixed path. Deform only the $g_x$ term there to the left semicircle, since it is entire and the deformation avoids zero. Now $|g_x e^{xz}|\le M_0/|\Re z|$, giving the same bound. Let $R_0\to\infty$.

Set $c=\operatorname{Res}_{s=d}Z_i(s)/d$. Apply this assertion to $f(t)=e^{-dt}N_i(e^t)-c$. Lemma 3 gives boundedness, the counting function has locally finitely many jumps, and absolute summation gives the transform
$$
 \frac{Z_i(d+z)}{d+z}-\frac c z .
$$
Lemma 8 gives exactly the required extension, including the removable singularity at zero. Convergence of the integral implies $e^{-dt}N_i(e^t)\to c$. In fact if this expression is $\ge c+\eta$ at arbitrarily large times it is $\ge(c+\eta)e^{-d\ell}>c+\eta/2$ on the following intervals of sufficiently small fixed length $\ell$. A value $\le c-\eta$ similarly bounds it by $(c-\eta)e^{d\ell}<c-\eta/2$ on preceding intervals, taking $0<\eta<c$. Both violate the integral Cauchy criterion. Finally summation by parts gives exactly
$$
 X^{-d}N_i(X)+d\int_0^{\log X}e^{-dt}N_i(e^t)dt
$$
for the left side of (5), giving $B_i=c+d\int_0^\infty f$. In particular $B_i$ is the constant Laurent coefficient of $Z_i$ at $d$. Indeed writing $Z_i(d+z)=dc/z+b_0+O(z)$ gives $g(0)=(b_0-c)/d$ and $B_i=c+dg(0)$. This proves both counts without requiring an error term in the ordinary count. $\square$

## Tail probabilities

**Lemma 10.** Write $Q_{L,T}(t)$ for the sum in part 2. For $t\ge1$ one has $Q_{L,T}(t)\ll t^{-d}$ and $\sigma\{TD_{L,T}>t\}=Q_{L,T}(t)+O(t^{-d-1})$. Both vanish above a constant times $\sqrt T$. On $[0,1]$ the sum is bounded uniformly.

**Proof.** By Lemmas 2 and 3 and dyadic subdivision,
$$
 \sum_{h_v\le X}h_v^{-a}\ll_a X^{d-a}\quad(0\le a<d,\ X\ge1).
 \tag{6}
$$
For the model event $TM>t$ only $h_v\le R^2T/t^2$ can contribute. The same restriction holds for the sum when $t>0$. This proves the sum bounds with (6), and Lemma 5 gives the support bound for the actual event.

For $t$ above a sufficiently large constant the height restriction implies $h_v\le T$. The corresponding caps of radii $R/\sqrt{h_vT}$ are pairwise disjoint, since the sum of two radii divided by their separation is at most
$R(\sqrt{h_v}+\sqrt{h_w})/\sqrt{2T}\ll1/t$.
In chord radius $z=2\sin(\theta/2)$ the probability density from surface polar coordinates is
$d\kappa_d z^{d-1}(1-z^2/4)^{(d-2)/2}$. Within each cap the last factor is $1+O(1/T)$, including $d=1$. Thus
$$
 \sigma\{TM>t\}=Q_{L,T}(t)+O(T^{-1}t^{-d}).
$$
By Lemma 2 the functions $V(s)$ are uniformly Lipschitz for $s\ge0$. Indeed on each positive linear piece the portion between two levels has length at most their difference, and the radial density on $[0,R]$ is bounded. The same reasoning works at level zero with the strict superlevel convention. For the constant $C$ of Lemma 5 and large $t>2C$,
$$
 0\le Q_{L,T}(t-C)-Q_{L,T}(t)
 \ll T^{-(d+1)/2}\sum_{h_v\ll T/t^2}h_v^{-(d-1)/2}\ll t^{-d-1}.
$$
Specifically $\{TM>t\}\subseteq\{TD>t\}\subseteq\{TM>t-C\}$. Take $t$ large enough that the disjoint cap computation applies at both ends. Its errors are $O(T^{-1}t^{-d})=O(t^{-d-1})$ in the relevant range $t\ll\sqrt T$, proving the estimate there. For bounded $t\ge1$ the uniform sum bound and the probability bound one suffice. $\square$

**Lemma 11.** The intermediate tail and all the assertions about $K_\alpha$ in part 2 hold.

**Proof.** Put $X=T/t^2\to\infty$ and $\lambda=L/X$. For large $t$ the upper height cutoff in $Q$ is automatic. For an orbit $i$ let
$\nu_{i,X}=X^{-d}\sum_{v\in i}\delta_{h_v/X}$.
Then
$$
 t^d Q_{L,T}(t)=\sum_i\int_{(0,R^2]}
 u^{-d/2}V_{i,\beta,\varepsilon_i{\bf1}_{u\ge\lambda}}(\sqrt u)\,d\nu_{i,X}(u).
 \tag{7}
$$
On bounded intervals these measures converge on all intervals with either endpoint convention to $d c_i u^{d-1}du$ by Lemma 9 and continuity of the limiting cumulative mass. For example, the cumulative mass up to $u>0$ is $X^{-d}N_i(Xu)$, and atoms at a fixed positive endpoint have vanishing mass by bracketing that endpoint between two nearby fixed ones. The contribution below $\eta$ is $O(\eta^{d/2})$ since it is bounded by a constant times $X^{-d/2}\sum_{h_v\le X\eta}h_v^{-d/2}$ by boundedness of $V$. Use (6), or the empty sum if $X\eta<1$. The limiting density gives the same bound. On $[\eta,R^2]$ the integrands are uniformly bounded and uniformly Lipschitz on either side of one possible jump, by Lemma 10's level estimate. Partition into small fixed intervals. Away from the jump use constant approximations on each interval and convergence of the masses. The one or two intervals touching the jump have uniformly small limiting mass, and the same upper bound up to $o(1)$ for the finite partition. Thus replacement by the limiting measures is uniform even with both parameters moving. Setting $s=\sqrt u$ gives $K(\beta,\lambda)$, and the scaled error from Lemma 10 tends to zero.

Integration in the opposite order gives
$$
 K_\alpha=2\sum_i c_i J_{i,\alpha,\varepsilon_i{\bf1}_{\alpha=0}}(d).
 \tag{8}
$$
For positive $\alpha$ the central contribution comes from $[0,a_{i,1})$ with profile $a_{i,1}-r$. All other positive components occur in gaps
$(a_{i,n}/\sqrt\alpha,a_{i,n+1})$ exactly when $\alpha>b_{i,n}/b_{i,n+1}$. They have tent profiles equal to distance to the nearer endpoint. At equality there is no gap. For $e=0$ the profiles are pointwise nondecreasing in $\alpha$ because the target sets shrink. The gap attaining the minimum ratio grows strictly above it, increasing the integral on a set of positive measure for every two distinct parameters in $[\alpha_*,1)$. The coefficients are positive. This proves the plateau and strict increase. At $\alpha=0$ every allowed orbit replaces its central profile by $\min(r,a_{i,1}-r)$ there, a strict loss of positive integral, and at least one such orbit exists.

Even the target formed using all integer pairings has gaps from $\sqrt{2n/\alpha}$ to $\sqrt{2n+2}$ for $1\le n\le1/(4(1-\alpha))$ and $\alpha\ge1/2$. The difference of the endpoint squares is $2(1-n(1-\alpha)/\alpha)\ge1$, so the widths are $\gg n^{-1/2}$. On the middle halves the distance for any orbit is at least a constant times $n^{-1/2}$. Integrating its $d$-th power with weight $r^{d-1}$ gives $\gg n^{-1}$ per gap. Equation (8) now implies divergence. $\square$

## Spherical averages and the limiting law

Let $\mathcal K$ denote the spatial rotation group and $a_t$ the boost acting by $(U,W)\mapsto(e^{-t}U,e^tW)$ and fixing the first $d$ coordinates. We include a mixing proof to fix the quotient and direction conventions.

**Lemma 12.** The quotient $\mathcal X=\mathcal G/\Gamma$ has finite invariant volume. For every compactly supported continuous $F$ on $\mathcal X$,
$$
 \int_{\mathcal K} F(a_t k\Gamma)\,dk\ \longrightarrow\
 \int_{\mathcal X}F\,d\mu\qquad(t\to+\infty)
 \tag{9}
$$
for rotation probability $dk$ and invariant probability $\mu$.

**Proof.** The map $g\mapsto go$ has compact fiber $\mathcal K$ over $o$ and admits a smooth section. In fact for $Z=(z,h)$ take the matrix
$$
 \begin{pmatrix}I+zz^{\mathsf T}/(1+h)&z\\z^{\mathsf T}&h\end{pmatrix}.
$$
It carries $o$ to $Z$ and acts as a boost in the time and $z$ directions since $|z|^2=h^2-1$, fixing the spatial orthogonal complement. It is the identity for $z=0$. This also gives smooth product coordinates $\mathbb H\times\mathcal K$ for the group. The group is connected since rotations are connected and each point of $\mathbb H$ is reached by a boost. Left translation of a volume density at the identity gives a smooth invariant density, also right invariant. Indeed the adjoint action preserves the nondegenerate form $\operatorname{tr}(XY)$ on its Lie algebra (spatial skew matrices and symmetric boost matrices give orthogonal definite blocks of opposite signs). The adjoint action therefore has determinant of absolute value one. This is the required Jacobian since in left-translated frames the differential of right translation by $g$ is conjugation by $g^{-1}$. The volume decomposes up to scale into hyperbolic volume and rotation probability along the fibers, since this product in local sections is left invariant, independent of the section and smooth. Thus Lemma 7 gives finite covolume for $\Delta_0$, hence for $\Gamma$, and inversion gives the asserted right quotient. Rotation probability is obtained in the same way from the invariant density on the compact rotation group.

Consider the unitary representation $\pi(g)F(x)=F(g^{-1}x)$ on $L^2(\mathcal X,\mu)$. It is strongly continuous by approximation with continuous compactly supported functions, for which this follows by uniform continuity on compact sets. Such functions are dense by coordinate boxes and ordinary Euclidean approximation. The only invariant functions are constants. Indeed for each $g$ the invariance holds almost everywhere, so by Tonelli applied to the indicator of inequality for almost every $x$ it holds for almost every $g$. The map $g\mapsto g^{-1}x$ is locally a diffeomorphism onto open sets and is surjective, so such an $x$ gives the same value almost everywhere.

We show weak convergence $\pi(a_t)F\to0$ for $F$ of mean zero. Along any sequence $t\to\infty$ a weakly convergent subsequence exists by boundedness, diagonal selection against a countable dense subset of $L^2$ and Hilbert space representation. Separability follows from the countable coordinate boxes with smooth density. Any such limit $v$ is fixed by all $n$ satisfying $a_{-t}na_t\to1$, since
$\|\pi(n)\pi(a_t)F-\pi(a_t)F\|=\|\pi(a_{-t}na_t)F-F\|\to0$.

For clarity, in each three-dimensional space of one transverse coordinate $z$, the last spatial coordinate and time, identify a vector with
$$
 \begin{pmatrix}2W&z\\z&2U\end{pmatrix}.
$$
Its determinant is the Lorentz norm on that space. The action $S\mapsto g S g^{\mathsf T}$ of $SL_2(\mathbb R)$, extended by identity on the other coordinates, preserves that norm and the future cone and lies in $\mathcal G$. Indeed by adding a multiple of one row to the other one obtains a nonzero first pivot, and elimination leaves a diagonal, positive up to $-I$ which acts trivially. These elementary operations and positive diagonals lie on paths from the identity. The diagonal $\operatorname{diag}(e^{t/2},e^{-t/2})$ induces $a_t$ and conjugation by it multiplies upper and lower unipotent parameters by $e^t,e^{-t}$ respectively. Thus $v$ is fixed by the upper unipotents $n(x)$ of every such copy. Write $\ell(y)$ for lower unipotents. For $r>0$ the product
$$
 n((r-1)/y)\,\ell(y)\,n((r^{-1}-1)/y)
 =\begin{pmatrix}r&0\\y&r^{-1}\end{pmatrix}
$$
tends to $\operatorname{diag}(r,r^{-1})$ as $y\to0$. Applied to $v$ its displacement norm equals that of $\ell(y)$ by unitarity, hence tends to zero. Therefore $v$ is fixed by all boosts $a_t$. Conjugating lower unipotents by these boosts to the identity now gives invariance under the lower unipotents as well.

These subgroups generate the full group. In the triple the infinitesimal action $S\mapsto XS+SX^{\mathsf T}$ of a trace-zero matrix is faithful. Vanishing on $I$ forces skew symmetry and vanishing also on diagonal matrices forces $X=0$. Thus the upper, lower and diagonal generators have independent images, spanning the three-dimensional Lorentz algebra there (one rotation and two boost parameters). Hence each triple supplies its spatial rotation and transverse boost by the inverse function theorem applied to products near the identity. In detail the product map of the three one-parameter subgroups has invertible differential within the triple group, giving a neighborhood of its identity. Sufficiently small steps along either rotation or boost in this neighborhood give the entire one-parameter group by taking powers. Rotating the transverse axes through the last spatial axis gives all coordinate plane rotations by conjugation, and these generate $\mathcal K$ by successive plane elimination. Rotations and $a_t$ carry $o$ to any point of $\mathbb H$ and include its stabilizer. This proves the assertion. Consequently $v$ is invariant and mean zero, so vanishes. Every subsequence has this same weak limit on extraction. By splitting off constants and taking adjoints we obtain mixing for either sign of $t$.

To transfer mixing to (9), take products $p=n_1^-(x_1)\cdots n_d^-(x_d)a_s$ of the lower unipotents just described and a small boost. The map $(x_1,\ldots,x_d,s,k)\mapsto pk$ is locally a diffeomorphism near zero parameters and every $k\in\mathcal K$. Indeed the differentials of the $d$ lower actions at $o$ are independent transverse directions, that of the boost is axial, and the kernel of projection at the identity is the rotation algebra. Right translation and compactness give a common parameter neighborhood. Choose a smooth compactly supported probability density there and average also over $k$. Its image in $\mathcal X$ has bounded compactly supported density by a finite cover by local diffeomorphisms. If $b$ is that density, the thickened average is $\langle\pi(a_{-t})F,b\rangle$, tending to $\int F\,d\mu$ by mixing since $\int b\,d\mu=1$. Since $a_tpa_{-t}$ has lower parameters $e^{-t}x_i$ and boost $s$, this average differs from the left side of (9) by arbitrarily little uniformly for $t\ge0$ on choosing the neighborhood sufficiently small. Here $\sup_x|F(gx)-F(x)|\to0$ as $g\to1$ follows by compact support. This proves (9). $\square$

**Lemma 13.** For every fixed $0\le\alpha<1$ and $t\ge0$,
$$
 \sigma\{TD_{\alpha T,T}>t\}\longrightarrow \mu\{Y_\alpha>t\}.
 \tag{10}
$$
The variable $Y_\alpha$ is almost surely finite and has no atoms.

**Proof.** For uniform $k\in\mathcal K$ take $x=k^{-1}$ applied to the north pole. After rotation by $k$ and application of $a_{\log T}$, the event $TD\le t$ is the presence of a transformed allowed point in the region
$$
 \alpha\le U+W/T^2\le1,\qquad 4W\le t^2(U+W/T^2).
 \tag{11}
$$
Indeed the original height is $T(U+W/T^2)$ and the squared distance is $4(W/T)/(T(U+W/T^2))$. At fixed $t$ all these regions on the future cone lie in $0\le U\le1$, $0\le W\le t^2/4$, a bounded set since the transverse squared length equals $4UW$. Their limiting inequalities omit the terms $W/T^2$ and force $U>0$ away from the vertex.

For each $g\Gamma$ there are only finitely many points $gw$ in any bounded closed set, uniformly from a fixed finite list of $w$ for nearby representatives, since the inverses are locally bounded. No point is zero. In particular a finite infimum in $Y_\alpha$ is attained, by the same boundedness at a larger threshold. Haar almost surely no allowed point is on a limiting boundary given by $U=\alpha$, $U=1$, or $4W=t^2 U$. For each fixed $w$ the map $g\mapsto gw$ is a submersion onto the nonzero future cone, since rotations give the angular directions and a boost along the direction gives scaling. In coordinates $(k,\omega)\in(0,\infty)\times S^d$ we have $U=k(1+\omega_{d+1})/2$ and $W=k(1-\omega_{d+1})/2$. A fixed positive $U$ fixes at most one height per direction, $U=0$ fixes the south ray, and $4W=t^2 U$ fixes the latitude $\omega_{d+1}=(4-t^2)/(4+t^2)$. All these sets have measure zero by ordinary polar integration, including when a latitude reduces to a pole, since $d\ge1$. Local product coordinates for the submersion (complete its component functions to a coordinate system by adding independent coordinate differentials) and countable union over $w$ give the assertion. This also excludes atoms at finite $t$.

Away from this null set the avoidance indicator of (11) is constant on a neighborhood for all sufficiently large $T$, equal there to the limiting indicator, by the local finite list and strict inequalities away from the boundaries. To use (9), take in each of the two limiting events a compact subset of these good points losing arbitrarily small measure. Both events are measurable by the countable set of vectors and local quotient sections. The compact approximation follows by regularity of smooth volume in countably many charts. Each compact subset has a finite neighborhood cover with the stated property and common large $T$, and admits a continuous compactly supported function between zero and one, equal to one on the subset and supported in the cover (use smaller coordinate balls and continuous cutoffs). Applying (9) gives the required lower limits for both events. This proves (10). Lemma 10 bounds the limiting tail by $O(t^{-d})$ for $t\ge1$, giving zero probability to $Y_\alpha=\infty$. $\square$

## Moments

**Lemma 14.** All moment assertions in part 3 hold.

**Proof.** Abbreviate the actual tail by $P_T(t)$ and $Q_{\alpha T,T}(t)$ by $Q_T(t)$. For each fixed $t\ge0$,
$$
 Q_T(t)\to Q_\infty(t)=d\sum_i c_i\int_0^1
 u^{d/2-1} V_{i,\alpha,\varepsilon_i{\bf1}_{u\ge\alpha}}(t\sqrt u)\,du
$$
by the same interval argument as (7), now at scale $X=T$. Lemmas 10 and 13 and the tail integral formula $\mathbb E Z^p=p\int_0^\infty t^{p-1}\Pr(Z>t)dt$ for nonnegative $Z$ (by integration of $p t^{p-1}$ and Tonelli) prove convergence of the moments for $0<p<d$. They also give, for $0<p<d+1$,
$$
 p\int_0^\infty t^{p-1}(P_T(t)-Q_T(t))\,dt\ \to\
 A_{\alpha,p}:=p\int_0^\infty t^{p-1}(\Pr(Y_\alpha>t)-Q_\infty(t))\,dt.
 \tag{12}
$$
Indeed the absolute integrands in (12) are bounded by a constant times $t^{p-1}$ below one and $t^{p-d-2}$ above one. The latter exponent is strictly less than $-1$ exactly for $p<d+1$. For the unsubtracted tail integral the corresponding large-$t$ exponent is $p-d-1$, giving the threshold $p<d$. At $p=d+1$ the left side is $O(\log T)$, and above $d+1$ it is $O(T^{(p-d-1)/2})$, by the common support bound.

Write $z=(p-d)/2$, $J_i^*=J_{i,\alpha,\varepsilon_i{\bf1}_{\alpha=0}}(p)$ and let $D_i^*=0$ for $\alpha=0$, $D_i^*=J_{i,\alpha,\varepsilon_i}(p)-J_i^*$ otherwise. Integration of the model, substituting $s=t\sqrt{h_v/T}$ and using $p\int s^{p-1}V(s)ds=J(p)$, gives
$$
 p\int_0^\infty t^{p-1}Q_T(t)dt
 =T^z\sum_i\left(J_i^*\sum_{\substack{v\in i\\h_v\le T}}h_v^{-d-z}
 +D_i^*\sum_{\substack{v\in i\\\alpha T\le h_v\le T}}h_v^{-d-z}\right).
 \tag{13}
$$
For $\alpha>0$ the last sum times $T^z$ is the integral of $u^{-d-z}$ on $[\alpha,1]$ against $\nu_{i,T}$. Thus it tends to $d c_i\int_\alpha^1 u^{-1-z}du$ by Lemma 9, including both endpoints. In particular the contribution of allowed centers that are themselves inside a positive lower cutoff window is retained in the finite term. For $z=0$ the first sum is (5). By (8) and (12) the logarithmic coefficient is $dK_\alpha/2$ and the constant is
$$
 A_{\alpha,d}+\sum_i J_i^*B_i+
 d\sum_i c_i D_i^*\int_\alpha^1 u^{-1}du ,
$$
where terms with the integral from $\alpha$ here and below are omitted for $\alpha=0$.

For $z>0$ the first series extended to infinity converges by dyadic summation and gives a strictly positive leading coefficient since every profile is positive on an interval. The part above $T$ multiplied by $T^z$ tends to $d c_i/z$. Indeed on $1<u=h_v/T\le B$ use Lemma 9 as before, and the scaled remainder above $B$ is $O_z(B^{-z})$ by the count bound on dyadic intervals. The stated leading asymptotic follows for every $z>0$ since all errors in (12) or its bounds are $o(T^z)$. For $0<z<1/2$ the additive constant is
$$
 A_{\alpha,p}-d\sum_i c_iJ_i^*/z+
 d\sum_i c_iD_i^*\int_\alpha^1 u^{-1-z}du .
$$
This proves part 3. $\square$

## The binary restrictions on $S^2$

Here $d=2$. We take $N=2^j$, $j\ge3$. A different modulus defining the same allowed set gives the same pairing lists at each vector and the same constants, as is seen by refining both orbit partitions at a common multiple and adding the counting coefficients. The vector $(1,2,2,3)$ ensures nonempty permission.

**Lemma 15.** An integer $u>0$ is a sum of two squares if and only if each prime $p\equiv3\bmod4$ occurs in it to even exponent. In $\mathbb Z[i]$ the prime $2$ ramifies with prime factor $1+i$, primes $p\equiv3\bmod4$ remain prime, and primes $p\equiv1\bmod4$ split into two nonassociate conjugate primes of norm $p$.

**Proof.** The Gaussian norm $|z|^2$ is Euclidean by rounding both coordinates of a quotient to nearest integers, giving remainder norm at most half the divisor norm. The Euclidean algorithm gives Bézout identities, so irreducibles are prime and induction on norm gives unique factorization up to units and order. The units are $\pm1,\pm i$. For $p\equiv3\bmod4$ there is no square root of $-1$ modulo $p$, since its multiplication would partition the nonzero residues into cycles of length four. Thus $p\mid a^2+b^2$ forces $p\mid a,b$. This gives the even valuation assertion and precludes a factor of norm $p$ in $p$, proving irreducibility. For $p\equiv1\bmod4$ the product of all nonzero residues is $-1$ by inverse pairing, and pairing $r$ with $-r$ instead gives $((p-1)/2)!^2\equiv-1\bmod p$. Hence $p$ divides $(r+i)(r-i)$ for some integer $r$ without dividing either factor. It splits, necessarily with factors of norm $p$, conjugate up to units. These are nonassociate because for $a+ib$ to be associate to its conjugate requires $ab=0$ or $|a|=|b|$, impossible for odd prime norm. Finally $2=-i(1+i)^2$. All Gaussian primes occur in these factorizations since a prime divides its own norm. Taking the norm of a Gaussian prime above each split or ramified prime and the norm of $p$ for each pair of inert factors proves sufficiency. $\square$

**Lemma 16.** Every primitive vector has odd height, one odd leg, and two even legs either both $0$ or both $2$ modulo four. Permute coordinates so the first leg of $v$ is odd. There is an integral basis $v,t,u_1,u_2$ with $v,t$ null, $B(v,t)=1$, and the $u_i$ orthogonal to that plane with Gram matrix $-I_2$. Modulo two,
$$
 v=(1,0,0,1),\quad t=(0,1,0,1),\quad
 u_1=(0,0,1,0),\quad u_2=(1,1,0,1).
 \tag{14}
$$

**Proof.** Reduction modulo four forces all legs even for even height, impossible here. For odd height it forces exactly one odd leg, and reduction modulo eight gives the second assertion. Begin with the second coordinate pole for $t$. Its pairing with $v$ is odd, so add twice an integral vector to obtain pairing one by primitivity. Its norm is divisible by four since the odd height square and the single odd spatial square cancel modulo four. Subtract half its norm times $v$ to get a null vector of the same parity. The plane splits integrally. In the positive version of the complementary binary lattice take a shortest vector, of squared length $A$, and extend to a basis whose second vector has squared length $C\ge A$ and inner product $D$ with $|D|\le A/2$, by subtracting multiples. Then $1=AC-D^2\ge3A^2/4$, hence $A=1$, $D=0$ and $C=1$. Modulo two the perpendicular vectors have the form $(x,x,z,x)$. The two odd-norm classes are precisely those displayed, and both occur since the basis is invertible modulo two. $\square$

**Lemma 17.** The arithmetic test of part 4 is necessary and sufficient.

**Proof.** The general integral vector of pairing $n>0$ is
$$
 w=Cv+nt+s u_1+r u_2,\qquad
 s^2+r^2=2nC,\qquad \gcd(C,n,s,r)=1
 \tag{15}
$$
where the equation and gcd impose nullity and primitivity. A nonzero null vector of positive pairing against future $v$ is automatically future. If a prime $p\equiv3\bmod4$ divides $n$, it divides both $s,r$ and so cannot divide $C$. The valuation of $2nC$ is even at $p$ by Lemma 15. This proves the necessary odd-part condition, also covering $s=r=0$ since then $C=0$ and $n=1$ by primitivity. Conversely when the odd-part condition holds one can start with $C=1$ and any representation of $2n$ by two squares.

If $n$ is odd, in this starting representation $s,r$ are odd since $2n\equiv2\bmod4$. By (14) the third leg of $w$ is odd. To change the even legs from $0$ to $2$ modulo four if needed apply $\tau_{v,2u_2}$. This integral unimodular map fixes $v$, and adds $2n u_2+(2r+2n)v\equiv2u_2\bmod4$. In coefficients the new solution is $(C',n,s',r')=(1+2r+2n,n,s,r+2n)$, with $(s')^2+(r')^2=2nC'$ and the same gcd by invertibility over the integers. Since the even legs are the first and second and agree modulo four, either the starting solution or this image makes both $2\bmod4$, which suffices.

If $n$ is even, (15) forces $s,r$ even by reduction modulo four, and hence $C$ odd by primitivity. In particular $C>0$. For $n=2^e u$ with $u$ odd, write $s=2^k S,\ r=2^k R$ as follows.
$$
 \begin{array}{c|c|c}
 e & S^2+R^2 & \text{parities}\\ \hline
 2k-1 & u C & \text{opposite}\\
 2k & 2u C & \text{both odd}
 \end{array}
 \tag{16}
$$
Indeed the 2-adic valuation of a sum of two squares after removing their common power of two is zero or one according as one or both remaining entries are odd. The first leg of $w$ is odd and the second and third are even.

Suppose $1\le k\le j-2$. Use the starting representation above. On any even leg where $2^k$ does not divide the corresponding leg of $v$, the term $Cv$ has valuation less than $k$ and the other terms are divisible by $2^k$ since $e\ge k$. That leg stays nonzero. On legs of $v$ divisible by $2^k$ we will toggle the bit $2^{k+1}$ independently modulo $2^{k+2}$. The vector $u_1$ controls leg three, $u_2$ leg two by (14). For each odd coefficient $S$ or $R$ change its sign if desired. The change in $w$ is $2^{k+1}$ times its basis vector modulo $2^{k+2}$. In the first row of (16), for the even coefficient $E$ we may instead replace $E$ by $E+2u$. The required change in $C$ is
$$
 \frac{(E+2u)^2-E^2}{u}=4(E+u).
$$
Thus $C$ stays odd, and the change in $Cv$ is invisible modulo $2^{k+2}$ on every leg currently under consideration. The transverse change is again $2^{k+1}$ times the corresponding basis vector modulo $2^{k+2}$. All choices preserve (15). In detail, at an odd prime dividing $u$ the new $S,R$ equal the old ones up to signs modulo that prime. If both were zero there, the change $4(E+u)$ also vanishes there, leaving $C\equiv1$ at that prime. Otherwise the two transverse entries cannot both vanish there. At two we have odd $C$, and any common prime must divide $n$. This proves primitivity also after simultaneous choices. Since toggling the indicated bit can always avoid zero, both legs are made nonzero modulo $2^{k+2}$ and hence modulo $2^j$. This includes $k=e=1$, for which the fixed $nt$ term need not vanish modulo $2^{k+1}$. In all cases the toggle acts on the bit of the full current leg of $w$ after the $nt$ term has been included. The two possibilities for that leg differ by $2^{k+1}$ modulo $2^{k+2}$, so at most one is zero, independently of the choice for the other leg.

If $k=j-1$, then $e\ge j$ since $j\ge3$. The term $nt$ vanishes modulo $2^j$. Multiplication by odd $C$ fixes $0,m$ separately and preserves their complement. On the two even legs the transverse terms add $m$ to exactly one leg in the first row of (16), with either choice realized at $C=1$ by interchanging $S,R$. If both residues are zero, one stays zero. If both are $m$, one becomes zero. In every other case one can toggle a zero if present, or else a leg different from $m$. In the second row both legs are toggled and the forbidden starting residue on either is precisely $m$. Finally if $k\ge j$ all terms except $Cv$ vanish modulo $2^j$, leaving precisely the condition that both residues be nonzero. These arguments apply to every primitive solution for necessity and to the starting solutions for sufficiency. $\square$

**Lemma 18.** For these restrictions $\alpha_*=1/2$. Uniformly for $\beta\le\rho$ the largest distance is eventually attained exactly at the six poles, with the value in part 4.

**Proof.** By Lemma 17 every spectrum contains
$$
 1,2,4,5,10,17,26,37,\ldots ,
$$
where the tail from $10$ is $\ell^2+1$ for all integers $\ell\ge3$ (its 2-adic exponent is zero or one). Ratios of consecutive larger to smaller terms are at most two, by inspection through $10$ and $(\ell+1)^2+1\le2(\ell^2+1)$ for $\ell\ge3$. Inserting additional terms preserves this bound, and $1,2$ are consecutive. This proves the threshold. In fact the successive differences of the square roots in this list are at most one. Through $10$ this follows by squaring $\sqrt b+1$ and comparing with the next value, and on the tail the derivative of $\sqrt{x^2+1}$ is less than one. Inserting terms can only reduce gaps. Thus every annular peak is at most $\sqrt2/2$, since its height is bounded by half the difference of the consecutive $a$'s. The central peak is at most $\sqrt2$. All centers other than the six poles have $h\ge3$, and the poles are excluded with central profile $\sqrt2-r$ on $[0,\sqrt2]$.

At a pole $D\ge\sqrt{2/T}$ by Lemma 5. For a maximizing point $x$, $\sqrt T M(x)\ge\sqrt2-O(T^{-1/2})$ by the same lemma. Every nonpolar term in $\sqrt T M$ is at most $\sqrt{2/3}$ and every annular term is at most $\sqrt2/2$. These strict margins force a polar central contribution, since only six such terms exist. Its value is $\sqrt2-\sqrt T|x-\xi_v|$, so $x$ is within $O(T^{-1})$ of some pole. At the north pole Lemma 5 also gives $D\le\sqrt{2/T}+O(T^{-1})$, hence the nearest pairing must be one because any higher pairing gives distance at least $2/\sqrt T$. Its height $k$ satisfies $T-O(\sqrt T)\le k\le T$, so exceeds $\rho T$ eventually. The axial coordinate is $k-1$ and the transverse squares sum to $2k-1$. Conversely every solution of this equation satisfying the stated restrictions gives an allowed primitive vector since $\gcd(k,k-1)=1$. Thus the largest such height up to $T$ lies in the window and gives precisely $\sqrt{2/H_j(T)}$. The same holds at every pole by symmetry.

For a point displaced by angle $0<\theta\ll T^{-1}$ from the pole, rotate a nearest vector about the axis by a multiple of $\pi/2$ so the azimuthal difference $\phi$ is at most $\pi/4$ in absolute value. These rotations preserve permission. Its angle $\psi$ from the pole is comparable to $T^{-1/2}$. Its dot product with the displaced direction exceeds that with the pole by
$$
 \sin\theta\sin\psi\cos\phi-(1-\cos\theta)\cos\psi
 \ \ge\ c\theta T^{-1/2}-\theta^2/2>0
$$
for all sufficiently large $T$. Thus every such displacement strictly decreases the nearest distance. This proves the exact assertion. $\square$

**Lemma 19.** In dimension two $\sum_i c_i=3/(2G)$.

**Proof.** We count all primitive directions directly. With $z,w\in\mathbb Z[i]$ relatively prime and not both zero, form the integral vector
$$
 (|z|^2-|w|^2,\ 2\Re(z\bar w),\ 2\Im(z\bar w),\ |z|^2+|w|^2).
 \tag{17}
$$
Its direction determines $z/w$ by dividing the complex transverse component by the height minus the first component, with the first positive pole corresponding to infinity. Conversely for any rational direction this gives a Gaussian rational or infinity and substitution recovers the direction. Reduced pairs exist and are unique up to a common unit by Lemma 15, including at infinity. Each rational direction has a unique primitive vector of positive height by clearing denominators and dividing by the gcd.

No odd prime $p$ divides every coordinate in (17). Such a prime would divide both norms and $z\bar w$. If inert it divides both $z,w$. If split, relative primeness forces one of the two conjugate primes to divide $z$ and the other to divide $w$, with neither shared. Then $z\bar w$ lacks one of the two factors of $p$, a contradiction. At $\varpi_0=1+i$ at most one entry of the pair is divisible. If just one is divisible the height is odd. If neither is divisible both norms are $1\bmod4$ and the height is $2\bmod4$, with all components even. Therefore the primitive height is $|z|^2+|w|^2$ in the first case and half this in the second.

Let $P=\prod_{\varpi}(1-|\varpi|^{-4})$, over one representative of each Gaussian prime up to units. For $|z|^2+|w|^2\le X$ the numbers of relatively prime pairs in the first and second cases are respectively
$$
 \frac{\pi^2}{2} X^2 P\left(\frac23+o(1)\right),
 \qquad
 \frac{\pi^2}{2} X^2 P\left(\frac13+o(1)\right),
 \tag{18}
$$
with the four-ball volume obtained by integrating disk areas. Each coset of a fixed sublattice of finite index has the reciprocal index as density in growing balls, by tiling and bounding the boundary shell of fixed thickness. At each prime the probability of simultaneous divisibility is $|\varpi|^{-4}$ since the quotient has order $|\varpi|^2$ by the determinant of multiplication. Distinct primes are independent for any finite set by Bézout and the Chinese remainder construction. At $\varpi_0$ the three allowed pairs of residue classes have equal density, two in the first case. For nonzero pairs the count of pairs simultaneously divisible by a given $\varpi$ with $|\varpi|^2\le X$ is $O(X^2/|\varpi|^4)$ by scaling the four-ball, and larger primes cannot occur. The tail is negligible by convergence of the sum of inverse fourth powers over the planar lattice. This proves (18).

By the prime splitting in Lemma 15,
$$
 P^{-1}=\left(\sum_{n\ge1}n^{-2}\right)G=\frac{\pi^2}{6}G.
$$
For the first equality expand absolutely convergent products using the multiplicative character which vanishes at even integers and is $1,-1$ at $1,3\bmod4$. The local factors at $2$, split and inert primes are respectively $(1-2^{-2})^{-1}$, $(1-p^{-2})^{-2}$ and $(1-p^{-4})^{-1}$. For the second equality, the imaginary part of $\sum_{n\ge1}r^n e^{inx}/n=-\log(1-r e^{ix})$ tends to $(\pi-x)/2$ for $0<x<\pi$ as $r\uparrow1$, bounded by $\pi/2$. Integrating from zero to $\pi$ gives $2\sum_{n\ {\rm odd}} n^{-2}=\pi^2/4$, which yields the formula.

Use $X=T$ and $2T$ respectively in (18) and divide by the four common units. The coefficient is $\pi^2 P(2/3+4/3)/8=3/(2G)$. $\square$

**Lemma 20.** The two tail constants in part 4 have the stated values.

**Proof.** Give each orbit mass $c_i$ and normalize by the total of Lemma 19. This is a probability on the finite orbit set invariant under integral future-preserving isometries by Lemmas 8 and 9. In particular the odd leg can be taken to be the first by symmetry. Use the spatial basis $e_r$, the vectors $E_r=(e_r,0)$ and the poles $p_r=(e_r,1)$. The map $\tau_{p_2,2E_3}$ changes the third leg by $2B(p_2,v)$ and the second by $2v_3+2B(p_2,v)$, where $v_r$ denotes a leg. These are both $2\bmod4$ since $B(p_2,v)$ is odd and $v_3$ even. Thus the two alternatives of Lemma 16 have equal conditional mass.

Within either case modulo four, for $2\le l<j$ the map $\tau_{p_2,2^l E_3}$ adds $2^l B(p_2,v)\equiv2^l\bmod 2^{l+1}$ to leg three. The change $2^l v_3+2^{2l-1}B(p_2,v)$ to leg two is zero modulo $2^{l+1}$. Interchanging two and three gives the other independent change. These maps and their inverses preserve all lower bits. Consequently in every given pair of classes modulo $2^l$ the four lifts have equal mass. Induction gives equal conditional mass to the $q^2$ pairs in each case modulo $2^j$. Each pair thus has mass $1/(2q^2)$ conditional on the position of the odd leg. Among the pairs of multiples of four, $q$ have the first even leg zero and $q$ have the second zero, with one overlap. The excluded fraction in the whole population is
$$
 F=\frac{2q-1}{2q^2}.
$$
There is no exclusion in the other parity case.

Through the threshold the radial target is $[\sqrt2,\infty)$ before possible adjunction of zero. With $d\kappa_d=1/2$ the central integrals are
$$
 \tfrac12\int_0^{\sqrt2}r(\sqrt2-r)^2dr=\tfrac16,\qquad
 \tfrac12\int_0^{\sqrt2}r\min(r,\sqrt2-r)^2dr=\tfrac1{12}.
$$
Equation (8) gives $K_\alpha=2(3/(2G))/6=1/(2G)$ for $0<\alpha\le1/2$ and $K_0=2(3/(2G))(F/6+(1-F)/12)=(1+F)/(4G)$. At $j=3$ this is $11/(32G)$. Together with Lemma 18 this completes the theorem. $\square$


## Basic analysis used in the proof

The following standard results are used in the indicated forms.

* For measurable functions on a measure space converging almost everywhere and bounded in absolute value by a common integrable function, the limit is integrable and the integrals converge. For a nonnegative measurable function on a product of two $\sigma$-finite measure spaces, either iterated integral equals its product integral, allowing infinity. For an absolutely integrable function both iterated integrals exist almost everywhere in their inner variable and give the same integral. These are the dominated convergence and Tonelli–Fubini theorems in W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, Chapters 1 and 8. The measures used here are smooth volumes in countably many charts, counting measures on countable sets, or measures on intervals or finite arcs, hence $\sigma$-finite. The nonnegative integrands in (8), the invariance argument in Lemma 12 and the tail integrations require no prior integrability. The signed bounds for the limit exchanges are given in Lemmas 9, 14 and 19. The Dirichlet series integrations in Lemmas 8 and 9 use absolute convergence in $\Re s>d$.
* For a positive regular Borel measure finite on compact sets of a locally compact second countable Hausdorff space, the continuous compactly supported functions are dense in $L^2$. This is the $p=2$ case of the density theorem in Rudin, *Real and Complex Analysis*, Chapter 3. In Lemma 12 the quotient by a discrete group is a second countable smooth manifold with a smooth positive volume density. Regularity follows in charts from regularity of Euclidean volume, and a countable atlas suffices.
* For a function holomorphic on a neighborhood of a simple closed piecewise smooth contour and its interior, the integral around the positively oriented contour is zero, and integration against $dz/(2\pi i(z-z_0))$ gives its value at an interior $z_0$. A locally uniform limit of holomorphic functions on an open set is holomorphic there. These forms of the Cauchy theorem, integral formula and convergence theorem are in Rudin, *Real and Complex Analysis*, Chapter 10. In Lemma 9 the contour and closed interior lie in the open half plane of convergence together with a strip about the compact imaginary segment supplied by continuation. The deformation region for the stopped transform excludes the pole of the Cauchy kernel. In Lemma 8 convergence on compact subsets follows from the height bounds or local geometric series there.
* A continuously differentiable map on an open subset of $\mathbb R^n$ with invertible derivative at a point restricts near that point to a continuously differentiable diffeomorphism onto an open set. See W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., McGraw-Hill, 1976, Theorem 9.24. The applications in Lemmas 12 and 13 use smooth maps in charts, with full rank verified there.


## Finite diagnostics

The proof above is independent of the following computations. The accompanying
standard-library program recomputes the tables. It uses integer arithmetic
for the spectra and hulls, rational enclosures for the changes in $K$, and
numerical evaluations for the final two comparisons.

### Pairings

For each odd $h$ put the odd leg first and positive, put the two even legs
in nonincreasing nonnegative order, and write the triple as
$(h-2r,2a,2b)$. Then $0\le r\le\lfloor h/2\rfloor$ and
$a^2+b^2=r(h-r)\le h^2/4$. Enumerating these representations and taking
the gcd gives exactly one representative per signed permutation class.
There are 41 centers through height 31. For each modulus we expand every
allowed class through 601 into all its distinct signed permutations.
For every center separately we form the set of observed pairings from 1
through 640. The counts below sum the set sizes over centers. Each run
compares all 640 membership bits with the theorem. The numbers of tests
with odd part $1,3,5,9$ respectively are $410,328,328,287$ per run.

| $j$ | Signed competitors | Predicted | Observed | Forbidden observed | Missing | Changes with shared odd prime and new $C\ne1$ |
|---|---:|---:|---:|---:|---:|---:|
| 3 | 370224 | 8611 | 8611 | 0 | 0 | 4510 |
| 4 | 463488 | 8988 | 8988 | 0 | 0 | 5166 |
| 5 | 523560 | 9048 | 9048 | 0 | 0 | 5330 |

There is also a direct construction check at every center and every tested
$n$, without a competitor height cutoff. We obtain the partner $t$ from
the signed classes through 31 with odd second leg and pairing one.
To find the perpendicular units, the projection of a spatial basis vector
$E_i$ off the plane has squared length $1+2v_i t_i$ in the positive
complement metric. Cauchy–Schwarz bounds the absolute $i$-th spatial
coordinate of a unit by its square root. Orthogonality to $v$ determines
its height. The program checks the whole Gram matrix and the parities of
(14). For every ordered nonnegative representation of $2n$ we try the
coefficient choices in Lemma 17, including each single change and the two
together when independent. Both (15) and the physical vector are checked
for nullity and primitivity after each choice, together with future sign
and pairing. The last column counts individual choices where an odd prime
of $n$ divides both initial transverse entries and the change alters $C$.
At least one allowed output is required exactly for the predicted pairs.

### Exact facet distances

For a unit normal $u$ the squared nearest chord distance is
$2-2\max_w u\cdot\xi_w$. By signed symmetry and sorting we can restrict
the normal ray to $(x,y,z)$ with $x\ge y\ge z\ge0$, $x>0$.
Changing signs to positive and swapping any inverted pair can only raise
the dot product, so in this chamber it suffices to retain sorted positive
directions. For each such direction $p/h$ intersect the triangle $x=1$
in the chamber with all the half planes
$$
 (kp-hq)\cdot (x,y,z)\ge0
$$
for other directions $q/k$. We store the vertices as primitive integral
rays. At a crossing with endpoint evaluations $s,t$ of opposite signs we
use the combination of the endpoints with weights $|t|,|s|$. This clips
each polygon exactly, including ties.

On the resulting cone the support is linear and positive off zero.
Its minimum on unit vectors occurs on an extreme ray. Indeed for a
positive combination of unit generators the support is at least the
smallest generator support times the sum of coefficients, and the norm is
at most that sum, strictly smaller for two distinct generators with
positive coefficients. Thus this calculation finds every minimizing ray.
The hull contains zero in its interior by independent sign changes of
one triple of nonzero legs. At a minimizing unit ray $u$ of support $b$,
the ball of radius $b$ is contained in the hull by the facet half planes.
The point $bu$ belongs to the boundary. Any facet through it has unit
normal $v$ with support $b(v)=b\,u\cdot v\le b$, hence $v=u$.
This identifies the minimum with the least facet distance. We compare
the rational squared distances $(p\cdot n)^2/(h^2 n\cdot n)$ for the
integral normals $n$. The height $H_j$ is searched independently using
the two-square equation in the statement.

Each row below holds for **each** $j\in\{3,4\}$ and **each**
$L/T\in\{0,1/2,3/4,9/10\}$. The sets of normals include all signs.

| $T$ | $H_j$ | In window | Least squared distance $=((H_j-1)/H_j)^2$ | All minimizing primitive normals |
|---|---:|---|---|---|
| 91 | 91 | yes | $8100/8281$ | $\{\pm e_1,\pm e_2,\pm e_3\}$ |
| 161 | 159 | yes | $24964/25281$ | $\{\pm e_1,\pm e_2,\pm e_3\}$ |
| 211 | 211 | yes | $44100/44521$ | $\{\pm e_1,\pm e_2,\pm e_3\}$ |

### Integrated profiles at level eight

For $j=3$ average over the eight equally weighted ordered pairs in
Lemma 20. For $\ell\ge8$ the inequality
$4(\ell^2+1)\ge3((\ell+1)^2+1)$ follows from
$\ell^2-6\ell-2\ge0$. Since all these values $\ell^2+1$ occur, the
pairing list through 65 suffices for every tested fraction. A tent on
$[l,r]$ contributes $(l+r)(r-l)^3/48$ to $J(2)$ by symmetry about the
midpoint and integration of the squared tent. The central integrals
are those of Lemma 20. The sum of the two mean integrals is multiplied
by $3/G$ to give $K_\alpha$.

| $\alpha$ | Mean central $J$ | Mean annular $J$ | $K_\alpha-K_{1/2}$ |
|---|---:|---:|---:|
| 0 | $11/96$ | 0 | $-0.17058500995374$ |
| $49/100$ | $1/6$ | 0 | 0 |
| $1/2$ | $1/6$ | 0 | 0 |
| $501/1000$ | $1/6$ | $0.000000003316724$ | $0.00000001086304$ |
| $3/4$ | $1/6$ | $0.032262464972938$ | $0.10566706384398$ |

The last column has absolute error below $10^{-14}$. To enclose it,
bound each endpoint by adjacent multiples of $10^{-22}$ via integer
square root and use lower and upper bounds separately on the sum and
positive difference of endpoints. For $G$, integrate the identity
$$
 \frac{1}{1+x^2}
 =\sum_{k=0}^{83}\frac{(1-x^2)^k}{2^{k+1}}
 +\frac{((1-x^2)/2)^{84}}{1+x^2}
$$
against $-\log x$ on $(0,1)$. Integration by parts gives
$\int_0^1 x^{2n}(-\log x)\,dx=(2n+1)^{-2}$, so the integral on the
left equals $G$ by the ordinary geometric expansion with absolutely
summable integrals. The finite sum uses successive differences of
these rational numbers by the binomial identity. The remainder lies in
$[0,2^{-84}]$. The verifier checks both ends of each resulting interval
against the last column.

### Unrestricted counts and the circle

For $S^2$ restore the sign and permutation multiplicities to the primitive
representatives, including zero or equal even legs. Lemmas 9 and 19 give
the subtracted logarithmic coefficient $3/G$.

| $X$ | $\sum_{h_v\le X}h_v^{-2}$ | Sum minus $(3/G)\log X$ |
|---|---:|---:|
| 201 | 21.2544430772 | 3.8848881230 |
| 601 | 24.8301073905 | 3.8732232830 |
| 1601 | 28.0368540556 | 3.8709342004 |

For the unrestricted circle all centers have the same pairing spectrum.
Indeed the rank-one complement in Lemma 2 has a generator of norm $-1$.
If the partner there has norm one, adding this generator makes it null,
and the resulting plane again splits with complement of norm $-1$.
Matching with a pole gives an integral future-preserving isometry.
At the pole there is pairing 1 with the other axis, and all $2n^2$,
$n\ge1$, occur. With $b=2n^2$ use transverse coordinate $2nc$ and
axial coordinate $k-b$, where $k=n^2+c^2$ and $c=1$ for even $n$,
$c=2$ for odd $n$. This is null, and $\gcd(k,b)=1$ since $k$ is odd
and $\gcd(n,c)=1$. These pairings have successive ratios at most four
in increasing order, so at both $\alpha=0,1/4$ the radial target before
adjoining zero is $[\sqrt2,\infty)$.

Write $T=((m+1/2)^2+1)/2$ and $r=\sqrt{2/T}-10/T$. Use the point
$(r\sqrt{1-r^2/4},1-r^2/2)$. The north contribution to $TM$ is 10
since $2r>\sqrt{2/T}$. Every other positive contribution requires
$\sqrt h\ge(\sqrt2-\sqrt{2/T})/r$ by separation from the north pole.
Consequently its upper bound $\sqrt{2T/h}$ is below 10 in these
tests, and for heights above $T$ it is at most $\sqrt2$.

For $D$ one can take both coordinates nonnegative by reflection. Besides
the axes, enumerate both orders of $(a^2-b^2,2ab)$ of height $a^2+b^2$
for coprime $a>b>0$ of opposite parity. To see completeness, in a
primitive nonaxial triple the height and one leg are odd by reduction
modulo four. Half the sum and half the difference of the height and
the positive odd leg are coprime since a common prime would divide both
the height and that leg, hence also the other leg. Their product is the
square of half the even leg, so they are two squares, giving exactly
this enumeration. Conversely coprimality and opposite parity prevent
any common prime in the triple.

| $m$ | $T$ | $T(D-M)$ for $\alpha=0$ | $T(D-M)$ for $\alpha=1/4$ |
|---|---:|---:|---:|
| 101 | 5151.625 | 0.502912260613 | 0.502912260613 |
| 301 | 45451.625 | 0.500883732081 | 0.500883732081 |
| 701 | 246051.625 | 0.500366648192 | 0.500366648192 |
