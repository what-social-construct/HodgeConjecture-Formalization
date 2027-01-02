# Extending the ruling projector

[Manuscript, §10](realization-square.pdf#page=10) · [Parity table](PARITY.md) · [Split pairing in Lean](INCIDENCE.md) · [The family of §9](QUADRIC-FAMILY.md)

Work over $\mathbf C$ with quasi-projective varieties and rational Chow groups graded by dimension. Write $BA=B\circ A$. Lean writes this composite in diagram order as `A ≫ B`. The [verification record](#verification-record) distinguishes the classical arguments below from the Lean results.

## One cycle

Let $X$ be smooth projective of dimension $2q$. For $Z\in\mathrm{CH}^q(X)$ with $s=\deg Z^2\ne0$, regard $Z$ as a correspondence $i:\mathbb L^{\otimes q}\to h(X)$, where $\mathbb L$ is the Lefschetz motive. Then $i^t i=s$ by intersection on the middle copy of $X$. Hence

$$
e_Z=i i^t/s=(Z\times Z)/s,\qquad
e_Z^2=e_Z,\qquad (X,e_Z)\simeq\mathbb L^{\otimes q}.
$$

The inverse on the summand is $i^t/s$. This argument takes place in Chow. For $v=\mathrm{cl}(Z)$ the subsequent Betti action on the middle degree is $\alpha\mapsto(\int_X\alpha\smile v)v/s$.

## Extension through a finite cover

**Proposition.** Let $S$ be smooth of pure dimension $m$, $U\subset S$ dense open and $D=S\setminus U$ with reduced structure. Let $X\to S$ be projective flat, smooth over $U$, with $X$ smooth of pure dimension $m+2q$. Let $T\to S$ be finite surjective with $T$ smooth of pure dimension $m$. Use [Corti–Hanamura, §3.1](https://www.ma.imperial.ac.uk/~acorti/download/md-ich.pdf#page=6). Suppose

$$
\begin{aligned}
 A_U&\in\mathrm{CH}_{m+q}(T_U\times_U X_U),&
 B_U&\in\mathrm{CH}_{m+q}(X_U\times_U T_U),\\
 p_U&\in\mathrm{CH}_m(T_U\times_U T_U),&
 p_U^2&=p_U B_U A_U p_U=p_U .
\end{aligned}
$$

Then $p_U$ has a unique extension $p$. For **every** pair of lifts $A,B$, the class $P=ApB$ in $\mathrm{CH}_{m+2q}(X\times_S X)$ is an idempotent restricting to $A_U p_U B_U$. In relative Chow motives there is an isomorphism

$$
(T/S,-q,p)\ \underset{pB}{\overset{Ap}{\rightleftarrows}}\ (X/S,0,P).
$$

**Proof.** For a smooth middle variety $Y$ projective over the base, compose by refined pullback along its diagonal followed by proper projection. This takes cycles of dimensions $a,b$ to dimension $a+b-\dim Y$ and commutes with open restriction by flat base change. Smoothness of the fiber products is unnecessary. In particular $BA$ has dimension $2(m+q)-(m+2q)=m$, and composition through $T$ gives $P$ dimension $2(m+q)-m$.

Put $W=T\times_S T$. The map $W\to S$ is finite, so $\dim W_D<m$. This includes $D=\varnothing$. The [localization sequence](https://stacks.math.columbia.edu/tag/02RX) gives

$$
 0=\mathrm{CH}_m(W_D)\longrightarrow\mathrm{CH}_m(W)
 \xrightarrow{\sim}\mathrm{CH}_m(W_U)\longrightarrow0.
$$

Lift $p_U$ by this isomorphism. Close representatives of $A_U$ and $B_U$ to obtain lifts on the mixed products. The two errors $p^2-p$ and $pBAp-p$ restrict to zero in the displayed group. Both therefore vanish. Now $P^2=A(pBAp)B=P$. The composites of the indicated arrows are $p$ and $P$, and each arrow is unchanged by the projectors on its ends. This proves the proposition.

Only $p$ is forced by the top-degree argument. Different incidence lifts give isomorphic summands via the common source. A direct closure of a representative of $A_U p_U B_U$ can differ from $P$ by a boundary class. Compare [de Cataldo–Migliorini, §4.1](https://arxiv.org/pdf/math/0204067#page=12). If $S$ is projective, pushing the supported correspondences into ordinary products preserves composition by proper compatibility of refined pullback, giving the absolute summand $(T,p)\otimes\mathbb L^{\otimes q}$.

**Scope.** The cover can ramify over $D$. Finiteness supplies the dimension bound. Smoothness of $T$ supplies the diagonal used in composition. If a singular cover is resolved, the new self-product over $D$ may have dimension at least $m$. The proof then needs a fresh dimension bound or a separate argument for the kernel.

## Constructing the two columns

Assume $X_U$ is a smooth quadric bundle of relative dimension $2q$ defined by a nondegenerate line-valued quadratic form on a vector bundle of rank $2q+2$. Let $F$ be the relative scheme of maximal planes, the zero locus of the restricted form on the tautological rank $q+1$ bundle in the relative Grassmannian. Étale locally the form is split, so $F$ has two smooth connected families of planes on each geometric fiber. Its Stein factor $T_U\to U$ is the finite étale scheme of these two components. Assume it extends to a smooth finite double cover $T$ with involution $\tau$. For the comparison with the discriminant cover in simple degeneration along a smooth divisor see [Auel–Bernardara–Bolognesi, Proposition B.5](https://www.math.univ-toulouse.fr/~mbernard/images/quadrics.pdf#page=40).

**Over the entire smooth open.** Let $g:F\to T_U$ be the connected part and $a:\mathcal L\to F$ the universal plane. Write $b:\mathcal L\to T_U\times_U X_U$ for the incidence map. For the Plücker class $H$ put $d=\dim F_{\bar t}=q(q+1)/2$ and $N=\int_{F_{\bar t}}H^d>0$, computed componentwise. Define

$$
 I_U=\frac{1}{N}\,b_*\big(c_1(a^*\mathcal O_F(1))^d\cap[\mathcal L]\big)
 \in\mathrm{CH}_{m+q}(T_U\times_U X_U).
$$

The dimension before cutting is $m+d+q$. The Chern class formula avoids any moving assumption on global sections. Proper pushforward and Chern classes commute with refined restriction to a smooth fiber, and $\mathcal L$ is smooth over $T_U$. Each sheet thus yields a degree-one combination of planes in its ruling. All those planes have the same Chow class. Indeed each component is a split homogeneous variety over a geometric point, and its points are connected by chains of rational curves. The universal family transports rational equivalence along such chains. For the two middle classes see [Elman–Karpenko–Merkurjev, Proposition 67.2](https://www.math.ucla.edu/~rse/old_book/Kniga.pdf#page=308).

**At the generic points.** Alternatively, on each component of $T_U$ take a closed point of the generic parameter variety. Over its finite residue field extension of degree $n$ there is an actual plane. Spread out after shrinking to a finite étale multisection, push down the universal plane and divide by $n$. The [degree formula](https://stacks.math.columbia.edu/tag/02RH) gives the same geometric generic class. Close representatives to extend. This proves the required generic normalization, without identifying the two lifts in the mixed Chow group. The Plücker construction gives the specified fiber classes on all of $U$.

## Normalization in Chow

Use $I_U$ from the preceding construction, or any incidence with the same two fiber classes. Write $I$ for a closure and $J=I^t$ for its transpose. Let $l_+,l_-$ be the classes of the two rulings on a geometric smooth quadric $Q$, and $h$ its hyperplane class. By the [middle Chow calculation](https://www.math.ucla.edu/~rse/old_book/Kniga.pdf#page=308), $l_++l_-=h^q$. On a plane $L\simeq\mathbf P^q$ the normal sequence has middle term $\mathcal O_L(1)^{q+1}$ and quotient $\mathcal O_L(2)$. The self-intersection formula gives

$$
 a=\deg l_+^2=\deg l_-^2=[x^q]\frac{(1+x)^{q+1}}{1+2x}
   =\frac{1+(-1)^q}{2},\qquad
 b=\deg l_+l_-=1-a.
$$

The second identity uses $\deg(l_+ h^q)=1$. Consequently $z=l_+-l_-$ has $s=\deg z^2=2(a-b)=2(-1)^q$.

**Why the fiber matrix suffices here.** Every component of $W$ of dimension $m$ dominates a component of $S$. There are no relations from dimension $m+1$. Over $U$ the self-product is finite étale, so each of its top components gives a disjoint nonempty set of ordered pairs at the geometric generic point of the corresponding base component. The coefficients on these pairs recover the original top cycle. Test **each** geometric generic point of $S$. There, flat restriction of the composition gives the intersection numbers on the quadric. Thus in $\mathrm{CH}_m(W)$, writing $\tau$ for the graph of exchange,

$$
 JI=a\,\Delta_T+b\,\tau,\qquad \tau^2=\Delta_T,\qquad
 p^-=(\Delta_T-\tau)/2.
$$

Put $A=I(\Delta_T-\tau)$ and $B=A^t/(2s)$. The preceding identities give

$$
 A^tA=(\Delta_T-\tau)(a\,\Delta_T+b\,\tau)(\Delta_T-\tau)
 =2s\,p^-,\qquad BA=p^-,\qquad
 P=Ap^-B=\frac{2}{s}\,I p^-J.
$$

Indeed the columns of $A$ on a split fiber are $z,-z$. The transpose pairs with these columns by intersection. The two sheets contribute $z\times z+(-z)\times(-z)$, giving $P_u=z\times z/s$. For a quadric surface $a=0$, $b=1$, $s=-2$, $JI=\tau$ and $P=-I p^-J$. The [split calculation](INCIDENCE.md) now derives the pairing from projection degrees on the entire divisor Chow group. Its specialized composition is compared with singular evaluation.

## Generic tests on the cover square

[Section 12](realization-square.pdf#page=12) separates three statements about $W$.

1. **Descent of coefficients.** At every degree-$m$ point $s$ of $S$, choose a field extension and two distinct sections covering the points of the extended fiber of $T$. The four ordered pairs cover the points of the extended square. Write $w_{sij}$ for their images in $W$. A table $b_{sij}$ defines a unique rational top Chow class iff it is constant on pairs with the same image. Indeed, finiteness preserves the field dimension grading and the reduced closures of the degree-$m$ points form a basis. Equality of the legs as field-valued maps tests membership in the diagonal. In particular no diagonal pair and crossed pair can share an image. Invariance under $(i,j)\mapsto(1-i,1-j)$ is sufficient, and can be stronger than necessary on a split cover.
2. **Composition on the finite square.** Let $\tau$ exchange the generic sheets. For the two residue-field maps $x,y$ of a top point, sample $C(x,x)D(x,y)+C(x,\tau x)D(\tau x,y)$. In diagram order this represents $D\circ C$. The product is defined on $W$ itself. It becomes a matrix product after evaluating on the chosen pairs. Its unit and exchange class are reduced graph cycles. If $\tau$ is a global involution, [finite pushforward by $\tau\times 1$](../HodgeConjecture/Correspondence/ExchangePushforward.lean) realizes the action of exchange in this product.
3. **Composition through a surface family.** Suppose a bilinear associative unital composition is given on the four relative Chow groups of §10 with $q=1$. Let $F$ be the reduced graph of $\tau$. In function order the two tests in `PairOver.surface_of_generic` are

$$
 (CF)_{sij}=C_{s,1-i,j}\quad\text{for every }C,\qquad
 (JI)_{sij}=\begin{cases}0&i=j,\\1&i\ne j.\end{cases}
$$

Apply the first test with $C$ the unit. Flipping a row of $F$ gives the diagonal, so the unit is $\Delta$. Apply it with $C=F$ to get $F^2=\Delta$. The second test identifies $JI$ with $F$ by (17). Consequently $p^- JI p^-=-p^-$ and $(-I p^-J)^2=-I p^-J$. The maps $I p^-$ and $-p^-J$ identify the two summands with the shift of §10.

**Remaining geometric input.** The [graph formula on representatives](../HodgeConjecture/Correspondence/GenericIncidence.lean) suffices for the first test when $\tau$ is involutive. For the second, compare the generic coefficient of the relative composite with the intersection degree of the two restricted incidences on the split quadric. [The degree calculation](rulings/RulingFamily.lean) supplies the numerical answer over each splitting field. Constructing relative diagonal composition and proving these comparisons remain open in Lean. The top coefficient test reads reduced supports. For the smooth base and generically étale cover of §10, the extended generic points have multiplicity one. Mere coverage of points would allow nilpotents.

## Moving the return incidence

[Section 13](realization-square.pdf#page=13) gives a direct calculation for the [family of §9](QUADRIC-FAMILY.md). Use function order, so $JI$ goes from $T$ through $X$ and back to $T$. Choose the two representatives

$$
 I_v=\{x_0=0,\ x_2=v x_3\},\qquad
 J_w=\{x_1=0,\ x_2=-w x_3\}.
$$

**Moving the transpose.** Write both incidences on the return product $Y=X\times_S T$. In local frames put $x=x_0$, $y=x_1$, $z=x_2$, $t=x_3$, $a=z-wt$ and $b=z+wt$. The sections $a,y$ have the same twist. On an overlap their representatives change by a common unit, so $a_i y_j=a_j y_i$. This gives one rational function $a/y$ on $Y$.

For the family of §9, $f$ has order one on the branch divisor, so it is nonsquare over the function field of $S$. The double cover is integral since its coordinate rings on trivializing affines are free over the base rings and inject into the generic quadratic field. Over an integral trivializing affine of $T$ with ring $R$, the homogeneous ring

$$
R[x,y,z,t]/(xy-(z-wt)(z+wt))
$$

embeds in $R[x,x^{-1},z,t]$ by eliminating $y$. Indeed reduction modulo $x$ takes the relation to a nonzero polynomial over a domain, so $x$ is regular in the quotient. These integral charts share a generic point. Thus $Y$ is integral of dimension $m+2$. The subschemes $I^t$ and $J$ are projective line bundles over $T$, hence prime divisors. The opens where $x$, $y$ or $t$ is nonzero cover the quadric by its equation. On $t=1$ the two restrictions to lines are $x=0,z=w$ and $y=0,z=-w$. On every chart the equation gives

$$
y\,\mathcal I_{I^t}=y(a,x)=(ya,yx)=(ay,ab)=a(y,b)=a\,\mathcal I_J .
$$

At the generic point of a prime divisor $D$, write $A=\mathcal O_{Y,D}$. For a nonzero $r$ and an ideal $H$ of finite colength, use

$$
0\longrightarrow A/H \xrightarrow{\ \cdot r\ } A/rH
\longrightarrow A/(r)\longrightarrow 0.
$$

Apply this twice to the common ideal. For a prime divisor $E$ the stalk of its ideal at $D$ is maximal if $D=E$ and the unit ideal otherwise. Subtracting lengths gives

$$
\operatorname{ord}_D(a/y)
=\ell(A/(a))-\ell(A/(y))
=\ell(A/\mathcal I_{I^t,D})-\ell(A/\mathcal I_{J,D})
=\mathbf 1_{D=I^t}-\mathbf 1_{D=J}.
$$

This computes every coefficient, including those over the branch. Therefore $\operatorname{div}_Y(a/y)=[I^t]-[J]$ as integral cycles and $J=I^t$ in rational Chow.

**Computing the meeting.** The incidence spaces are smooth projective line bundles over $T$. On $Z=I\times_X J$, the two vanishing coordinates and $x_2=v x_3$ imply that $x_3$ locally generates the unit ideal. On this chart, trivializing $L$ over $\operatorname{Spec}R$, use $x=x_0/x_3$, $y=x_1/x_3$, $z=x_2/x_3$. The maps into the middle space become the two closed immersions defined by $x$ and $y$ in $B=R[x,y,z]/(z^2-f-xy)$. The free basis $1,z$ over $R[x,y]$ makes $y$ regular before and after setting $x=0$. Thus the two-term free resolution of $B/(y)$ stays exact in positive degree after tensoring with $B/(x)$, with quotient $R[z]/(z^2-f)$. The first label is $z$ and the return label is $-z$. These equations also hold when $f=0$. The first projection identifies $Z$ with $T$, so the outer map $e$ is the exchange graph under that identification.

**Comparison to relative Chow.** In [relative composition](https://www.ma.imperial.ac.uk/~acorti/download/md-ich.pdf#page=6) take the refined pullback along the diagonal of the smooth middle space. Its support has the expected dimension $2(m+1)-(m+2)=m$. Near the intersection the two maps are Cartier immersions. The [proper intersection multiplicity formula](https://stacks.math.columbia.edu/tag/0B01) gives the fundamental cycle of the scheme intersection. The projection onto $W$ pushes it to the graph with degree one. This proves $JI=e_*[Z]=F$ and hence $-I p^-J=-I p^-I^t$. Only the last substitution uses the divisor argument.

**Lean boundary.** The [local square](../HodgeConjecture/Correspondence/MovedRuling.lean) and [exact sequences](../HodgeConjecture/Correspondence/RulingIntersection.lean) work over an arbitrary commutative ring. The graph computation keeps the scheme structure. The [global gluing](../HodgeConjecture/Correspondence/RulingCharts.lean) takes the cartesian charts and label identifications on a cover as input. If $T$ is reduced then $Z$ is reduced and its degree-$m$ generic stalk lengths are one. [The computed product](../HodgeConjecture/Correspondence/MovedIncidence.lean) uses the finite push of that fundamental cycle. Its identification with the product of a given composition law is an explicit hypothesis in `surface_of_moved`.

The [divisor calculation](../HodgeConjecture/Correspondence/RulingDivisor.lean) takes two prime supports on an integral Noetherian scheme with a dimension function, one reference chart and compatible charts at the generic points of all prime divisors. It derives the rational function and the integral relation. The [transpose theorem](../HodgeConjecture/Correspondence/RulingTranspose.lean) uses the actual pullback symmetry and the two closed immersions. It requires integral sources and return product, the dimensions and codimensions above, and the chart data for the two image supports. The [affine line quotients](../HodgeConjecture/Correspondence/PrimeLines.lean) supply the equations on $t=1$ via `Chart.ofLines` given a section-ring identification matching the two kernels. The global projective construction, its integrality and chart identifications, and the refined composition comparison remain written steps.

## Relative comparison for the family of §9

Use the [specific coordinates of §9](QUADRIC-FAMILY.md), with $U=S\setminus V(f)$, $T=\{v^2=f\}$, $\tau(v)=-v$ and $\sigma(x_2)=-x_2$. Here choose the **explicit** incidence on $T\times_S X$ cut out by $x_0=0$, $x_2=v x_3$. It is a projective line bundle over $T$, hence the closure of its restriction over $U$. Put $E=(\Delta_X-\Gamma_\sigma)/2$ in $\mathrm{CH}_4(X\times_S X)$. We claim

$$
              -I p^- I^t=E\qquad\text{in }\mathrm{CH}_4(X\times_S X).
$$

1. **Over the open.** Pull back along $T_U\to U$. The nowhere zero section $v$ trivializes the pullback of the line bundle, and $y_3=v x_3$ gives the constant quadric $x_2^2-x_0x_1=y_3^2$. The two lines, the involution and both graph classes are now constant. The two lines meet and are distinct, hence belong to opposite rulings. Both projectors are the product of the base with $-z\times z/2$ by the [split surface calculation](QUADRIC-FAMILY.md#two-projectors-on-the-total-space). The trace of pullback is multiplication by two, so the equality descends to $U$.
2. **Over the boundary.** Let $\delta=P-E$. Localization represents it by a class on $X_D\times_D X_D$. On the second factor the cone equation $x_2^2=x_0x_1$ admits the action
   $[x_0:x_1:x_2:x_3]\mapsto[x_0:t^2x_1:t x_2:x_3]$ for $t\in\mathbf G_m$. This is defined over $D$ even when the line bundle is nontrivial. The elements $1,-1$ act as the identity and $\sigma$. They induce the same Chow action. For each integral cycle, translate it over $\mathbf G_m$, take the closure over $\mathbf P^1$ and push forward the divisor of $(t-1)/(t+1)$. The two fibers occur with multiplicity one and the function is a unit at zero and infinity. Pushing to the family square gives $\Gamma_\sigma\delta=\delta$.
3. **On the sign part.** The incidence equations give $\Gamma_\sigma I=I\tau$, so $\Gamma_\sigma P=-P$. Also $\Gamma_\sigma E=-E$. Thus $\delta=-\delta$, and rational coefficients force $\delta=0$.

This establishes relative equality directly. Pushing to the absolute product recovers $e_-$ of §9. In the blowup notation there, the exceptional family over $T$ maps by $(p,bj)$ onto these lines with generic degree one, so $I$ gives $F$ and $-I^t$ gives $G$.

## Realization and the remaining question

For a smooth fiber let $v_u=\mathrm{cl}(z_u)$ and $\gamma_u=v_u\cap[Q_u]$. Then

$$
 (P_u)_*\alpha=\frac{\langle\alpha,\gamma_u\rangle}
 {\langle v_u,\gamma_u\rangle}\,v_u .
$$

The formula is unchanged by replacing $\gamma_u$ with a nonzero rational multiple. Identifying a chosen vanishing line with that line requires a comparison. For the **whole fourfold** of §9 the [collapse calculation](QUADRIC-FAMILY.md#a-collapse-of-the-whole-fourfold) gives $K=\ker r_*=H_4(X)^-$. The projector just compared acts by $e_-$, so $\langle P_*\alpha,\gamma\rangle=\langle\alpha,\gamma\rangle$ for every $\gamma\in K$. Its complementary class lies in $\operatorname{im}r^*$. The two source cycles of (12) give the lifts in this family. The global negative subspace can have dimension greater than one.

For other families the output across the discriminant is a summand of the smooth total model over $S$. Identifying it on a singular fiber or with another collapse requires additional work. For general Hodge classes one must still construct enough algebraic correspondences to detect and lift the chosen residual direction.

## Verification record

The [parity table, §10](PARITY.md#10--extending-the-ruling-projector), [§12](PARITY.md#12--descending-the-ruling-pairing) and [§13](PARITY.md#13--moving-the-return-incidence) link to the audited declarations. Lean proves the boundary vanishing and restriction isomorphism for rational Chow groups, and constructs the projector and isomorphism of summands given compatible composition. It derives the signed normalization from the sheet pairing and proves the comparison criterion from equivariance, agreement over the open and fixed boundary action. The geometric operations supplying those hypotheses, the plane family and its intersection calculation, the cone action on Chow, and the Betti identification above are written arguments. The [separate split proof](INCIDENCE.md) verifies the mixed classes, their geometric degrees and the kernel comparison for a single split surface against the pinned research checkout. It leaves the relative diagonal operation as a geometric input.
