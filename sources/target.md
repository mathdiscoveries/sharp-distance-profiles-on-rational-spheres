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
