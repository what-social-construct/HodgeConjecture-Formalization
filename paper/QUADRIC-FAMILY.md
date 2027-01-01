# A quadric bundle with a global ruling projector

[Manuscript](realization-square.pdf) · [Parity table](PARITY.md) · [Smooth quadric check](QUADRIC-PROJECTOR.md)

**Scope.** This is a classical argument over $\mathbf C$ with rational coefficients. Lean checks the algebra, evaluation and transfer steps listed in the parity table. The schemes, blowups, motivic comparison and passage to a continuous map on the projective family are written mathematics. The example has a section and a global involution. Its Hodge conclusion falls within [Vial, Proposition 7.4](https://arxiv.org/pdf/1203.2650#page=22).

## Two parameters

Let $S$ be a smooth connected projective surface, $L$ a line bundle and $f\in H^0(S,L^2)$ a section cutting out a nonempty smooth divisor $D$. Write $\mathbf P$ for lines. In $\mathbf P_S(\mathcal O^3\oplus L^{-1})$ take

$$
X_\lambda:\quad x_2^2-x_0x_1=\lambda f x_3^2,\qquad X=X_1,\quad Y=X_0 .
$$

Here $x_3$ takes values in $L^{-1}$ before projectivization. Varying the point of $S$ gives quadric surfaces in $X$ with cone fibers along $D$. Varying $\lambda$ degenerates the **whole fourfold** to $Y$. The projective family is flat since its equation cuts a Cartier divisor in every projective-space fiber over $S\times\mathbf A^1$. The fourfold $X$ is smooth. At a cone vertex $x_3\ne0$ and the derivative in the base directions is nonzero. The total family is singular at vertices over $D$ at $\lambda=0$. We make no semistability assumption.

The double cover $T\to S$ is $v^2=f$ in the total space of $L$, with involution $\tau(v)=-v$. It is smooth and projective. Over $S\setminus D$ the two lines $x_0=0,\ x_2=\pm v x_3$ lie in opposite rulings. A small loop around $D$ exchanges them. They coalesce along $D$.

## Two projectors on the total space

The involution $\sigma:x_2\mapsto -x_2$ preserves every equation above. Its graph and the diagonal give

$$
e_\pm=\tfrac12(\Delta_X\pm\Gamma_\sigma)\in\mathrm{CH}^4(X\times X)_{\mathbf Q}.
$$

Graph composition gives complementary orthogonal idempotents. Their supports lie over $S$ and both graphs extend over the singular quadric fibers. We use ordinary correspondences on the **smooth total space** $X$. In [Chow motive notation](https://stacks.math.columbia.edu/tag/0FG9) the summands are $(X,e_\pm,0)$.

On a smooth fiber $Q$, let $a,b$ be the two ruling classes and $z=a-b$. In $\mathrm{CH}^2(Q\times Q)$ the diagonal has middle terms $a\times b+b\times a$. The graph has middle terms $a\times a+b\times b$. The two outer terms agree. These formulas follow by the projective bundle formula for $(\mathbf P^1)^4$ and the actions on $1,a,b,[\mathrm{pt}]$. Thus the fiberwise graph expression is

$$
e_{-,Q}=-\tfrac12 z\times z,\qquad \deg(z^2)=-2 .
$$

The global graph formula realizes this sign projector without a global choice of ruling.

## The invariant part

Forgetting $x_2$ gives $\pi:X\to P=\mathbf P_S(\mathcal O^2\oplus L^{-1})$ with coordinates $[x_0:x_1:x_3]$. It is everywhere defined and finite flat of degree two by the monic equation in each chart. On Chow and Betti groups,

$$
\pi_*\pi^*=2,\qquad \pi^*\pi_*=1+\sigma^* .
$$

Indeed $X\times_P X$ has the diagonal and the graph as its two top-dimensional components, each with generic multiplicity one. The branch locus has lower dimension. The same identities hold after products with every smooth projective test variety. Thus $h(X)^+\simeq h(P)$ via $\pi^*$ with inverse $\pi_*/2$.

## The sign part

Project instead from the section $B=[0:1:0:0]\simeq S$ to $P'=\mathbf P_S(\mathcal O^2\oplus L^{-1})$ with coordinates $[x_0:x_2:x_3]$. The graph closure has two blowup descriptions,

$$
 X\xleftarrow{\ b\ } W=\operatorname{Bl}_B X
 \simeq \operatorname{Bl}_T P'\xrightarrow{\ d\ }P'.
$$

The projection ideal on $X$ cuts out $B$. On $P'$ the inverse rational map is
$[x_0^2:x_2^2-fx_3^2:x_0x_2:x_0x_3]$.
Its base ideal equals $(x_0,x_2^2-fx_3^2)$ near the center, where $x_3$ is invertible in local coordinates. The center is $T$ by $v=x_2/x_3$. Both graph closures are blowups of the respective base ideals. Compare projection from a regular section in [Kuznetsov–Shinder, §2](https://arxiv.org/pdf/1612.07193#page=8).

For the exceptional divisor $j:J\hookrightarrow W$ of $d$ with projection $p:J\to T$, set

$$
F=b_*j_*p^*,\qquad G=-p_*j^*b^* .
$$

Both centers have codimension two. In the [blowup formula](https://arxiv.org/pdf/1203.2650#page=14) the retraction of $j_*p^*$ is $-p_*j^*$ because the normal line is $\mathcal O_J(-1)$. The splittings are equivariant. For $b$ the extra summand comes from the fixed section $B$. For $d$ the summand from $P'$ is fixed because the action preserves the base and hyperplane class. The action on $T$ is $\tau$.

Consequently $b^*b_*$ and $j_*p^*(-p_*j^*)$ are both the identity on the negative summand of $W$. With $e_T^-=(1-\tau^*)/2$ this gives

$$
 F e_T^- G=e_-,\qquad G e_- F=e_T^- .
$$

The argument on Chow groups works after product with any smooth projective test variety. By [Manin's identity principle](https://stacks.math.columbia.edu/tag/0FGK), with $\mathbb L$ the Lefschetz motive,

$$
 h(X)\simeq h(P)\oplus (h(T)^-\otimes\mathbb L).
$$

The blowups include the ramification divisor. There is no further sign summand supported on $D$. In another family an extension may fail to be idempotent. The [boundary lemma](../HodgeConjecture/LinearAlgebra/BoundaryProjector.lean) corrects a nilpotent defect. Boundary support alone gives no such nilpotence.

## A collapse of the whole fourfold

Write $w=(x_2,(x_0-x_1)/2,\mathrm i(x_0+x_1)/2)$, $Q(w)=\sum w_k^2=x_2^2-x_0x_1$ and $A=\sum |w_k|^2$. For real $0\le t\le1$ leave $x_3$ fixed and put

$$
 w_t=w-\frac{(1-t)Q(w)}
 {A+\sqrt{A^2-(1-t)|Q(w)|^2}}\,\overline w
$$

when $w\ne0$, with $0_t=0$. Since $|Q|\le A$, the fraction has modulus at most one. Thus $\|w_t\|\le 2\|w\|$ and continuity holds also at zero. Scaling $w$ by a complex number scales $w_t$ by the same number. The map fixes the null cone. In particular $x_3=0$ forces $w_t=w\ne0$ on the family. The formulas therefore descend to the projective bundle and commute with $\sigma$.

If $c$ denotes the real coefficient of $Q(w)\overline w$ in the subtracted term, then
$Q(w_t)=Q(w)(1-2cA+c^2|Q(w)|^2)=tQ(w)$.
The path sends $X_\lambda$ to $X_{t\lambda}$ and fixes $Y$. Together with $\lambda\mapsto t\lambda$ it retracts the family over a disk onto $Y$ as $t$ goes from one to zero. Put $r:X\to Y$ equal to the endpoint on $X_1$. We do not identify this continuous map with a morphism of mixed Hodge structures.

On $Y$, $\sigma$ is homotopic to the identity. Rotate the last two coordinates of $w$ by $\pi u$ and multiply all of $w$ by $\exp(\mathrm i\pi u)$ for $0\le u\le1$. The null cone is preserved and the endpoint flips only $w_1=x_2$ in one-based indexing. Thus $\operatorname{im}r^*$ is fixed. Conversely, composing the path on $X$ with projection forgetting $x_2$ gives a homotopy from $\pi$ to $\pi_0 r$. Since $\pi^*$ has the full invariant image,

$$
\operatorname{im} r^*=H^4(X)^+,\qquad
 K=\ker(r_*:H_4(X)\to H_4(Y))=H_4(X)^- .
$$

The second equality follows by rational evaluation, or [§6 and the involution lemma](../HodgeConjecture/Realization/CollapseInvolution.lean). It uses no Poincaré duality on the singular target.

## Actual cycles for correction and descent

For $\alpha\in\mathrm{Hdg}^2(X)$, $e_T^-G\alpha$ is a rational divisor class on $T$ by [Lefschetz $(1,1)$](https://www.claymath.org/wp-content/uploads/2022/06/hodge.pdf#page=2). Choose a divisor $A_T$ representing it. The class $\pi_*\alpha$ on $P$ has a Chow representative $A_P$ by the projective bundle formula. Its three coefficients on $S$ are in degrees four, two and zero, represented respectively by points, divisors and the fundamental class. Then

$$
Z_\alpha=F(A_T)+\tfrac12\pi^* A_P,\qquad
\mathrm{cl}(Z_\alpha)=e_-\alpha+e_+\alpha=\alpha .
$$

The first cycle matches every evaluation of $\alpha$ on $K$. The second realizes the descended remainder on $X$ by algebraic transport from $P$. It requires no reverse specialization of cycles from $Y$.

**A sign and dimension check.** Take $S=\mathbf P^2$, $L=\mathcal O(1)$ and $f$ cutting out a smooth conic. The cover $T$ is the smooth quadric surface $v^2=f$ in $\mathbf P^3$. Its invariant $H^2$ is the hyperplane line by the same double-cover calculation. Thus $a-b$ generates the negative part. The class $u=\mathrm{cl}(F(a-b))$ spans $H^4(X)^-$. By the projection formula $F^\dagger=-G$, so

$$
\int_X u^2=-\int_T (a-b)^2=+2 .
$$

For $\gamma=u\cap[X]$ the correction coefficient is $\langle\alpha,\gamma\rangle/2$. The sign changes from the surface calculation because the exceptional divisor has normal degree $-1$. This check concerns a single global vanishing line. A general branch curve can give a larger negative space, and the algebraic correction only needs to match the Hodge image in its dual.
