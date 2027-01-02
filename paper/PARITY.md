# Parity table for the realization square

[Manuscript](realization-square.pdf) · [Source](main.tex) · [Main theorem](../HodgeConjecture.lean) · [Audit](../Verify.lean)

The manuscript uses $q$ for codimension. At positive codimension Lean writes $q=p+1$. Throughout, $A=\mathrm{CH}_{d-q}(X)_{\mathbf Q}$, $V=H^{2q}(X(\mathbf C),\mathbf Q)$ and $E$ is the rational filtration test. The comparison is horizontal.

$$
\begin{array}{ccc}
 A & \xrightarrow{c} & V\\
 \downarrow P && \downarrow Q\\
 A & \xrightarrow{c} & V
\end{array}
\qquad cP=Qc.
$$

Links point to this repository. Omit the root namespace `HodgeConjecture` when reading declaration names. For readability, `GH` stands for `GeometricHodge`, `RS` for `RealizationSquare`, `LD` for `GeometricHodge.LocalData` and `AC` for `AmbientCycleClass`. The status column records the inputs used by each step. A definition introduces no existence claim.

## §§1–2 · Compatibility and the quotient

| Manuscript | Lean declaration | Hypotheses and conclusion |
|---|---|---|
| Target | [`GH.hodgeClasses`](../HodgeConjecture/Realization/GeometricHodgeStatement.lean) · [`GH.At`](../HodgeConjecture/Realization/GeometricHodgeStatement.lean) · [`GH.Statement`](../HodgeConjecture/Realization/GeometricHodgeStatement.lean) | Definitions. Test fixed independently of $c$. Only $E\subseteq\operatorname{im}c$ is required. |
| Main diagram | [`RealizationSquare`](../HodgeConjecture/LinearAlgebra/RealizationSquare.lean) · [`RS.compl`](../HodgeConjecture/LinearAlgebra/RealizationSquare.lean) | Two linear idempotents over $\mathbf Q$ and the commuting equation. Taking both complements preserves it. |
| (2) Off-diagonal blocks | [`RS.commutes_iff_offDiagonal`](../HodgeConjecture/LinearAlgebra/RealizationSquare.lean) | Both vanish iff the square commutes. The proof needs idempotence of $Q$ alone. |
| (1) Represented image | [`RS.map_range`](../HodgeConjecture/LinearAlgebra/RealizationSquare.lean) · [`RS.range_eq_map_iff`](../HodgeConjecture/LinearAlgebra/RealizationSquare.lean) | Compatibility gives the intersection with $\operatorname{im}c$. Equality with the entire Betti summand requires coverage. |
| (3) Obstruction | [`RS.part`](../HodgeConjecture/LinearAlgebra/RealizationSquare.lean) · [`RS.Obstruction`](../HodgeConjecture/LinearAlgebra/RealizationSquare.lean) | Quotient of $\operatorname{im}Q\cap E$ by $c(\operatorname{im}P)\cap E$, using the comap along subtype inclusion. |
| (3) Vanishing | [`RS.obstruction_iff_lift`](../HodgeConjecture/LinearAlgebra/RealizationSquare.lean) · [`RS.obstruction_iff`](../HodgeConjecture/LinearAlgebra/RealizationSquare.lean) | `Subsingleton` is vanishing of the quotient. A target vector in the summand lifts iff it has a projected lift. |
| (4) Theorem 1 | [`RS.coverage_iff`](../HodgeConjecture/LinearAlgebra/RealizationSquare.lean) · [`GH.at_iff_obstructions`](../HodgeConjecture/Realization/GeometricRealizationSquare.lean) | Assuming $Q(E)\subseteq E$, both obstructions vanish iff $E$ is covered. |
| Counterexample | [Final examples in Verify](../Verify.lean) | For $c=0$ on $\mathbf Q$, $P=Q=1$, vanishing fails for the whole target and holds for the zero target. |

The two rulings in §2 illustrate the difference between (1) and full coverage. The example and the Galois comparison are external background. Neither repository is a build dependency.

## §3 · A square from one integral support

| Manuscript | Lean declaration | Hypotheses and conclusion |
|---|---|---|
| Cycle map | [`LD.cycleMap`](../HodgeConjecture/Realization/GeometricCycleFamily.lean) · [`LD.respectsSupports`](../HodgeConjecture/Realization/GeometricCycleFamily.lean) | Requires local data in the specified degree. The source is the rational Chow quotient. |
| (5) Restriction kernel | [`AC.ker_away`](../HodgeConjecture/Realization/OrientedCycleClass.lean) · [`AC.ker_away_eq_map`](../HodgeConjecture/Realization/OrientedCycleClass.lean) | Pair exactness and trace identify the kernel. Crossing and residue hypotheses identify its Chow lift. |
| Signed difference | [`Specialization.aVanishingCycle`](../Solution.lean) · [`Specialization.exists_vanishingReflection`](../HodgeConjecture/LinearAlgebra/VanishingReflection.lean) | The difference is second minus first. A cyclic kernel gives a reflection even for a zero generator. |
| Betti projector | [`Specialization.signProjector`](../HodgeConjecture/LinearAlgebra/ReflectionProjector.lean) · [`Specialization.signProjector_idempotent`](../HodgeConjecture/LinearAlgebra/ReflectionProjector.lean) · [`Specialization.range_signProjector`](../HodgeConjecture/LinearAlgebra/ReflectionProjector.lean) | $Q=(1-T)/2$ is idempotent for an involution. Its image is the space of signed differences. |
| Chow projector | [`RS.exists_projected_lift`](../HodgeConjecture/LinearAlgebra/ProjectedLift.lean) | If $\operatorname{im}Q\subseteq c(L)$, choose a section into $L$. The projected image meets $\ker c$ trivially. |
| Theorem 2 | [`LD.SupportSquare`](../HodgeConjecture/Realization/GeometricRealizationSquare.lean) · [`LD.exists_supportSquare`](../HodgeConjecture/Realization/GeometricRealizationSquare.lean) · [`LD.supportSquare`](../HodgeConjecture/Realization/GeometricRealizationSquare.lean) | Realizes the same $W$ with $L=\mathbf Q[W]$. The chosen linear section is noncanonical. |
| (6) Kernel and image | [`LD.SupportSquare.coverage`](../HodgeConjecture/Realization/GeometricRealizationSquare.lean) · [`LD.SupportSquare.ker_eq_map`](../HodgeConjecture/Realization/GeometricRealizationSquare.lean) | $\ker\rho_W=\operatorname{im}Q_W=c(\operatorname{im}P_W)$. No period test. |
| Local vanishing | [`LD.SupportSquare.obstruction_vanishes`](../HodgeConjecture/Realization/GeometricRealizationSquare.lean) | Holds for every target $E$ on this one summand. The complement still needs separate control. |

## §4 · Assembly and the signed witness

| Manuscript | Lean declaration | Hypotheses and conclusion |
|---|---|---|
| Filtration comparison | [`GH.Variety.mem_piece_iff_of_comparison`](../HodgeConjecture/Realization/GeometricFilteredComparison.lean) · [`GH.Variety.at_iff_of_comparison`](../HodgeConjecture/Realization/GeometricFilteredComparison.lean) | A supplied pure structure and middle-step equality identify the classical test. |
| Independent test | [`GH.ker_period`](../HodgeConjecture/Realization/GeometricPeriodTests.lean) · [`GH.PeriodTest`](../HodgeConjecture/Realization/GeometricPeriodTests.lean) | Finite Betti dimension, independent zero-period supports, rationally independent measured periods and $b_{2q}\le r+s$. |
| (7) Theorem 3 | [`GH.PeriodTest.hodgeClasses_eq_iSup_ker_away`](../HodgeConjecture/Realization/GeometricPeriodTests.lean) · [`LD.hodgeClasses_eq_iSup_projected`](../HodgeConjecture/Realization/GeometricRealizationSquare.lean) | The period test proves spanning by restriction kernels. Local data turn them into projected Chow images. |
| Recovery modulo $B$ | [`Residual.mem_iff_detected` · `mem_iff_enlarge` · `mem_iff_lift_mod`](../HodgeConjecture/LinearAlgebra/ResidualDetection.lean) | For fixed $D_i$, membership in $M=B+\sum_i D_i$ is equivalent to detection by every separator and to enlargement of every intermediate $B\subseteq C\subseteq M$ missing $\alpha$. If $c(L_i)=D_i$, it is equivalent to a lift modulo $B$ in $\sum_i L_i$. |
| Chosen Chow lift | [`LD.lift_mod_iff_detected` · `LD.lift_of_detection`](../HodgeConjecture/Realization/GeometricRealizationSquare.lean) | Apply (6) with $D_i=E\cap\operatorname{im}(T_i-1)$. The detected support can vary with the functional. If $B\subseteq\operatorname{im}c$, correct the error to lift $\alpha$ exactly. No period test enters this equivalence. |
| Witnessed difference | [`LD.exists_witnessed_difference`](../HodgeConjecture/Realization/GeometricRealizationSquare.lean) | Given these data and $\alpha\in E$ with $\ell(\alpha)\ne0$, produce $i,x,z$ with $z\in\operatorname{im}P_i$, $c(z)=T_ix-x\in E$ and $\ell(c(z))\ne0$. |
| Dual detection | [`GH.detect_by_periods`](../HodgeConjecture/Realization/GeometricPeriodTests.lean) · [`LD.specialization`](../HodgeConjecture.lean) · [`Specialization.descent`](../Solution.lean) | The application uses (6) for lifting and periods for detection. |

## §5 · All codimensions

| Manuscript | Lean declaration | Hypotheses and conclusion |
|---|---|---|
| Local inputs | [`GH.ChartData`](../HodgeConjecture/Realization/GeometricChartData.lean) · [`GH.ChartData.toLocalData`](../HodgeConjecture/Realization/GeometricChartData.lean) | Positive-dimensional supports require traces and residues. Crossing vanishing is an input from support dimension two on. |
| Descent | [`AC.hasComponentResidues_iff`](../HodgeConjecture/Realization/LocalCycleClass.lean) · [`AC.hasResidues_iff_killsPrincipal`](../HodgeConjecture/Realization/CycleResidues.lean) | The crossing forget map vanishes on the relevant principal relations. Residues then kill the relations in absolute cohomology. |
| $q=0$ | [`GH.component_connected`](../HodgeConjecture/Realization/GeometricConnected.lean) · [`GH.bijective_zero`](../HodgeConjecture/Realization/GeometricConnected.lean) · [`GH.at_zero`](../HodgeConjecture/Realization/GeometricConnected.lean) | Component paths and the normalized indicator map give the degree-zero target. |
| $q=d>0$ | [`GH.principalDegrees`](../HodgeConjecture/Realization/PrincipalDegrees.lean) · [`GH.ChartData.ofDegree`](../HodgeConjecture/Realization/PointDegreeDescent.lean) · [`GH.chartsOfSupports`](../HodgeConjecture.lean) | Point data are constructed. The top-codimension period test remains an input. |
| $q>d$ | [`GH.hodgeClasses_eq_bot_of_dim_lt`](../HodgeConjecture/Realization/GeometricAboveDimension.lean) · [`GH.at_of_dim_lt`](../HodgeConjecture/Realization/GeometricAboveDimension.lean) | The filtration test admits only zero. |
| Theorem 4 | [`GH.statement_of_supports`](../HodgeConjecture.lean) | Conditional on chart data for $1\le q<d$ and period tests for $1\le q\le d$. |

## §6 · Testing a class on a collapsing cycle

Here $r$ is an actual continuous map on complex points, $K=\ker r_*$ in homology and $B=\operatorname{im}r^*$ in cohomology. The relevant known part in $E$ is $E\cap B$.

| Manuscript | Lean declaration | Hypotheses and conclusion |
|---|---|---|
| Evaluation | [`SingularHomologyEvaluation.natural` · `evaluation_represent`](../HodgeConjecture/Realization/Betti/SingularHomologyEvaluation.lean) | Naturality is unconditional. Representing every dual test by a homology class uses finite Betti dimension. |
| Descent | [`Collapse.push_zero_iff` · `Collapse.descends_iff`](../HodgeConjecture/Realization/Betti/Collapse.lean) | A cohomology class comes from the target iff it annihilates $K$. No dimension bound. |
| Chosen class | [`Collapse.separator_iff`](../HodgeConjecture/Realization/Betti/Collapse.lean) · [`LD.lift_mod_iff_vanishing`](../HodgeConjecture/Realization/GeometricCollapse.lean) | With finite Betti dimension and local data, projected Chow recovery modulo $B$ is equivalent to detecting every vanishing homology class that sees the chosen class. |
| (8) | [`Collapse.correction_iff`](../HodgeConjecture/Realization/Betti/Collapse.lean) · [`GH.at_iff_cyclic_collapse`](../HodgeConjecture/Realization/GeometricCollapse.lean) | For $K=\mathbf Q\gamma$, lift $E\cap B$. If $E$ pairs nontrivially with $\gamma$, also supply one realized Hodge class with nonzero pairing. Together these are necessary and sufficient for `At`. |
| Support test | [`LD.difference_mem_ker_away` · `LD.pairing_ne_zero_of_homotopy` · `LD.at_of_collapse_and_homotopy`](../HodgeConjecture/Realization/GeometricCollapse.lean) | Maps homotopic off $W$ with different pushforwards of $\gamma$ force a nonzero pairing with $c([W])$ under local data. Its Hodge type, the collapsed kernel and the descended lifts are separate inputs. |
| Quadric cone | [`Collapse.quadric_correction_iff` · `quadric_correction_detected` · `quadric_lift`](QUADRIC.md) | Separate check against the pinned research modules. Uses the signed ruling pair and the ruling sum. No research imports in the default build. |

## §7 · Which section detects a separator?

Write `F` for `GH.Fourfold` and `R` for `HodgeConjecture.Separator` in this table. In §7, $B$ is any subspace of $E$, independent of the image in §6. For the exact lift it must have Chow witnesses. The index set may be empty or infinite.

| Manuscript | Lean declaration | Hypotheses and conclusion |
|---|---|---|
| (GD) | [`R.Detects` · `undetected` · `mem_undetected` · `detects_iff` · `all_iff`](../HodgeConjecture/LinearAlgebra/SeparatorDetection.lean) | For a perfect pairing $D\simeq E^*$ and linear tests $r_i$ on $D$, detection for $\alpha$ iff $K=B^\perp\cap\bigcap_i\ker r_i\subseteq\alpha^\perp$. Detection for all classes iff $K=0$. |
| (9), linear form | [`R.recovery_iff`](../HodgeConjecture/LinearAlgebra/SeparatorDetection.lean) | Given $\ker r_i=M_i^\perp$ for each $i$, (GD) iff $\alpha\in B+\sum_i M_i$. Algebraic sums need only finitely many terms per class. |
| Fourfold restriction | [`F.Section.restrict` · `Ambient` · `Comparison`](../HodgeConjecture/Realization/FourfoldDetection.lean) | $X,Y_i$ are smooth projective complex schemes of dimensions four and three. Each $g_i:Y_i\to X$ is proper over $\mathbf C$. The test is the actual degree-four `SchemeBetti.pullback` on $E$. Selecting resolutions of a specified linear system is external. |
| Pushforward square | [`F.Comparison.adjoint` · `adjoint_apply` · `formula` · `square`](../HodgeConjecture/Realization/FourfoldDetection.lean) | Use `LocalData` in codimensions two and one, Hodge type for both maps, a symmetric perfect pairing on $E$, the upstairs pairing and a Chow map $p_i$ with the projection formula on integral divisors. Then $\mathrm{cl}_X p_i=(g_i^*)^\dagger\mathrm{cl}_i$ on the Chow quotient. |
| (9), Chow form | [`F.Comparison.annihilator` · `F.lift_mod_iff` · `F.lift`](../HodgeConjecture/Realization/FourfoldDetection.lean) | Assume the upstairs pairing separates pullbacks and `At` in codimension one for the upstairs map. Then $M_i=\mathrm{cl}_X(\operatorname{im}p_i)$ has annihilator $\ker g_i^*$. Detection iff some $z\in\sum_i\operatorname{im}p_i$ satisfies $\mathrm{cl}_Xz-\alpha\in B$. If $B\subseteq\operatorname{im}\mathrm{cl}_X$, detection gives an exact lift. |
| Surface selection | [`F.Comparison.extract`](../HodgeConjecture/Realization/FourfoldDetection.lean) · [`F.Section.allows` · `F.Ambient.generator`](../HodgeConjecture/Realization/FourfoldSupport.lean) | Assume each integral divisor maps to zero or a rational multiple of its integral surface image. A nonzero pullback detects such an image $W$. Its generator lies in both $\operatorname{im}p_i$ and the fixed support projector range. Include these images in any restricted family. |
| Signed lift | [`Specialization.exists_separatorReflection`](../HodgeConjecture/LinearAlgebra/SeparatorReflection.lean) · [`F.witnessed_difference`](../HodgeConjecture/Realization/FourfoldSupport.lean) | For each ambient separator $\varphi$, represent $\varphi\vert_E$ by $\beta$. Under (GD) the reflection fixes $B$, preserves $E$ and restriction away from $W$, and gives the lift $-2\varphi(\alpha)[W]/\varphi(\mathrm{cl}_X[W])$. The two reflections need not coincide. |
| Raw relations | [`R.rawRelations` · `mem_rawRelations_iff`](../HodgeConjecture/LinearAlgebra/RelationDetection.lean) · [`R.exists_reading` · `exists_restriction_reading`](../HodgeConjecture/LinearAlgebra/RelationSequence.lean) | Exactness at the two middle terms gives a map to $(\ker s^\vee)^*$ sending $\delta v$ to $u\mapsto u(v)$. This is canonical and injective on $\ker\mathrm{sp}$. Its extension outside that kernel is arbitrary. |
| Splitting | [`R.detects_iff_split_relations`](../HodgeConjecture/LinearAlgebra/RelationDetection.lean) | Given the comparison of zero tests on separators, detection iff for each separator some relation has nonzero reading on its $P$ or $1-P$ component. Only the sum identity is needed. |
| Two rulings | [`TwoRulings.component_readings` · `graph_zero` · `separator` · `chow_witness` · `detects_vertical`](RULINGS.md) | Separate Lean check at research revision `cd3501fdf1a100e59eb57b2bb77d32f954801288`. Component readings $1,-1$, total zero and Chow witness $H-2[Z_a]$. The family itself is a classical illustration. |

**The next geometric input.** For primitive separators, take an isolated-singularity section $Z$ and a smoothing. With twists understood, the proposed sequence is

$$
H^3_{\mathrm{lim}}\xrightarrow{s}\bigoplus_p V_p
 \xrightarrow{\delta} H^4(Z)\xrightarrow{\mathrm{sp}}H^4_{\mathrm{lim}} .
$$

Supply exactness, $\mathrm{sp}(\beta\vert_Z)=0$ and agreement of vanishing before and after resolution. For a reducible $Z$ take all components together in the latter comparison. Lean then constructs the raw rational reading. [Saito, Proposition 1 and Theorem 1](https://arxiv.org/pdf/0806.1461#page=2) identify the relevant Hodge test using $\mathrm{Hom}_{\mathrm{HS}}(\mathbf Q,\mathrm{Gr}^W_0 R_{Z,1})$, where $R_{Z,1}$ is the unipotent part of $\ker s^\vee$. This additional comparison, an action on that space, and a nonzero pairing for each separator still need geometric proofs. Existence of a nonzero relation alone does not imply (GD).

The presentation assumes the proper Chow map and its generator law. It does not derive a pushforward for resolutions from the finite case. Classical normalization, the cup and Gysin identifications, [Lefschetz $(1,1)$](https://www.claymath.org/wp-content/uploads/2022/06/hodge.pdf#page=2) for these maps and construction of detecting divisors remain outside this formalization. No identification with the full divisor-support kernel is used. For the scope of the universal problem see [Thomas, Theorem 1.1](https://arxiv.org/pdf/math/0212216#page=1) and [Brosnan–Fang–Nie–Pearlstein, §6](https://www.math.umd.edu/~pbrosnan/Papers/gg-current.pdf#page=16).

## §8 · Algebraic detection of vanishing homology

Here $e=\varepsilon_r:E\to K^*$ uses the actual singular evaluation, $D=\ker e$ and $C$ is a subspace of $E$. The geometric application uses the preimage of $\operatorname{im}\mathrm{cl}$ under $E\hookrightarrow H^{2q}$.

| Manuscript | Lean declaration | Hypotheses and conclusion |
|---|---|---|
| (10) | [`CollapseObstruction.includeKernel` · `evalQuot` · `shortExact`](../HodgeConjecture/LinearAlgebra/CollapseObstruction.lean) | For any rational linear $e$ and $C$, inclusion on $D/(D\cap C)$ is injective, its image is the kernel of evaluation on $E/C$, and the latter surjects onto $e(E)/e(C)$. No dimension bound or splitting. |
| Independence | [`evalQuot_eq_zero_iff` · `includeKernel_remainder` · `remainder_eq` · `remainder_eq_zero_iff`](../HodgeConjecture/LinearAlgebra/CollapseObstruction.lean) | Given $c\in C$ with $e(c)=e(\alpha)$, the class of $\alpha-c$ is independent of $c$ and vanishes iff $\alpha\in C$. |
| Collapse | [`Collapse.evaluate` · `ker_evaluate` · `obstruction_sequence` · `GH.at_iff_collapse`](../HodgeConjecture/Realization/CollapseEvaluation.lean) | For a continuous map of the actual point space, $D=E\cap\operatorname{im}r^*$. For any cycle map, `At` iff $D\subseteq C$ and $e(C)=e(E)$ by `CollapseObstruction.coverage_iff`. |
| (11) | [`PairingCorrection.mulVec_iff` · `exists_mulVec_iff` · `all_ones_counterexample`](../HodgeConjecture/LinearAlgebra/PairingCorrection.lean) | The rows span $K$ and the columns form a finite family. The equations hold iff the explicit remainder is in $D$. Solvability iff the requested evaluation is in the column span. |
| Recovery | [`GH.Fourfold.transport` · `chosen` · `reconstruct`](../HodgeConjecture/Realization/FourfoldReconstruction.lean) | Under §7 comparisons, `chosen` needs one solution and an adjoint decomposition of its remainder upon descent. `reconstruct` uses column coverage at $\alpha$ and recovery for any descending solution. Both give the sum of correction and pushforward cycles. |
| Product | [`ProductProjector.projector_idempotent` · `projector_smul` · `projector_neg` · `reflection_sq` · `projector_action`](../HodgeConjecture/LinearAlgebra/ProductProjector.lean) | Given a bilinear product $p$ in a rational algebra satisfying $p(a,b)p(c,d)=\deg(b,c)p(a,d)$ and $\deg(z,z)\ne0$, the normalized self-product is an idempotent invariant under nonzero rescaling. Realization uses the separate contraction law. |
| Two actions | [`ProductProjector.square` · `complement_descends`](../HodgeConjecture/Realization/CorrespondenceSquare.lean) | Algebra actions compatible on products give both projectors of one square. If the product realizes evaluation on the generator of a cyclic kernel with matching degree, subtracting its action gives a topological pullback. |

## §9 · A motive from the ruling exchange

The [family proof](QUADRIC-FAMILY.md) uses a smooth projective surface, a smooth nonempty branch divisor, a section and a global exchange. It is a classical specialization. The entries below specify the verified parts.

| Manuscript | Lean declaration | Hypotheses and conclusion |
|---|---|---|
| Fiber graph | [`QuadricProjector.graph_cycle` · `graph_projector` · `crossed_descends` · `separated` · `nonzero`](QUADRIC-PROJECTOR.md) | On the smooth split surface, the crossed projection distinguishes the two graph classes modulo rational equivalence. Their half-difference is a nonzero convolution idempotent in the graph algebra. |
| Fiber action | [`graphActions` · `loop_action` · `normalized_tensor` · `projector_square` · `reconstruction`](QUADRIC-PROJECTOR.md) | The action on the graph span is multiplicative and compatible with divisor Chow, Betti and loop exchange. The tensor contraction agrees on Betti. The separate check at `cd3501fdf1a100e59eb57b2bb77d32f954801288` does not identify an exterior product in Chow. |
| Coordinate contraction | [`QuadricContraction.q_path` · `path_one` · `path_fixed` · `path_smul`](../HodgeConjecture/Realization/QuadricContraction.lean) · [`norm_path_le` · `continuous_path`](../HodgeConjecture/Realization/QuadricContinuity.lean) | The path on complex triples is homogeneous and jointly continuous, scales the quadratic equation by $t\in[0,1]$ and fixes its zero locus. |
| Kernel | [`Collapse.fixed_iff_anti`](../HodgeConjecture/Realization/CollapseInvolution.lean) | For an involution and a continuous collapse, the pullback image is the fixed space iff the homology kernel is the negative space. |
| Transfer | [`BlowupTransfer.Splitting` · `transfer_sign` · `transfer_inverse` · `minusEquiv`](../HodgeConjecture/LinearAlgebra/BlowupTransfer.lean) | Equivariant retractions from a common space with fixed complements identify the negative eigenspaces. |
| (12) | [`BlowupTransfer.reconstruct`](../HodgeConjecture/LinearAlgebra/TransferReconstruction.lean) | Given those splittings, the trace identity and two compatible cycle actions, witnesses for the two source classes give the displayed sum and the sign correction. |
| Other extensions | [`BoundaryProjector.lift_of_nilpotent_defect` · `lift_of_nilpotent_ker`](../HodgeConjecture/LinearAlgebra/BoundaryProjector.lean) | For a ring map, a proposed lift with nilpotent defect can be corrected. A nilpotent restriction kernel suffices if a lift exists. The graph construction in §9 avoids both assumptions. |

The formalization still needs the projective family, its graph and blowup correspondences, the projective contraction and homotopy, cycle comparisons and the two geometric source lifts. The exact sequence and transfer identities do not produce such a family for arbitrary varieties.

## §10 · Extending the ruling projector

[Geometric proof, construction and comparison](FINITE-COVER.md) · [Separate two-sheet calculation](INCIDENCE.md)

For (13) let $S$ be Noetherian and locally of finite type over a field $k$, with the field dimension function bounded by $m$. Take a dense open $U$, any closed immersion $D\to S$ supported outside $U$, a finite $T\to S$ and $W=T\times_S T$. In the next table `FB` stands for `SchemeCycles.FiniteBoundary`. Correspondence declarations are in `Incidence`. Lean writes $BA$ as `A ≫ B`.

| Step | Checked Lean declarations | Hypotheses and scope |
|---|---|---|
| Open Chow restriction | [`SchemeCycles.rationalChowOpenRestriction` · `rationalChowOpenRestriction_surjective`](../HodgeConjecture/Cycles/RationalChowOpenRestriction.lean) · [`rationalPrincipalRelations_map_openRestriction`](../HodgeConjecture/Cycles/PrincipalRelationLifting.lean) | Restriction descends to rational equivalence. Principal relations over the open lift by closure of the support and transport of the function. |
| (13), vanishing | [`FB.boundary_lt` · `generic_mem` · `boundary_cycles` · `boundary_chow` · `selfProduct_boundary_chow`](../HodgeConjecture/Cycles/FiniteBoundary.lean) | The degree-$m$ rational Chow group of $W_D$ is a subsingleton. No smoothness, étaleness, surjectivity or irreducibility is required. |
| (13), isomorphism | [`SchemeCycles.gradedOpenRestriction_injective` · `rationalChowOpenRestriction_bijective` · `rationalChowOpenEquiv` · `FB.product_restriction_bijective`](../HodgeConjecture/Cycles/TopRestriction.lean) | It suffices that the generic point of every support of degree $m$ belongs to the open. Finite pullback gives this for $W$. The proof lifts relations directly. |
| Summands | [`Factor.projector_idem` · `Factor.summandIso` · `Factor.map_projector` · `ofLifts` · `extend` · `compare`](../HodgeConjecture/Correspondence/IncidenceExtension.lean) | From $p^2=pBAp=p$, the arrows $Ap,pB$ give an isomorphism in the Karoubi envelope. Functors preserve the formula. Two lifts through the same $p$ give isomorphic summands. |
| Relative groups | [`Composition` · `Composition.Compatible`](../HodgeConjecture/Correspondence/Composition.lean) · [`PairOver.restrict` · `cover_bijective` · `restrict_surjective` · `extend_factor`](../HodgeConjecture/Correspondence/FiniteCover.lean) | Also take $X\to S$ quasi-compact and locally of finite type. On actual rational Chow groups in dimensions $m,m+q,m+2q$, supply unital associative bilinear compositions that commute with restriction and an open factor. The lift of $p$ is unique. |
| (14), normalization | [`single` · `sign_idem` · `signed` · `signed_pairing` · `ofRulings` · `surface_projector`](../HodgeConjecture/Correspondence/RulingNormalization.lean) | Given an involution and $JI=a\Delta+b\tau$ with $a\ne b$, derive $A^t A=2s p^-$ for the signed arrows, $s=2(a-b)$. For a single cycle the degree pairing is an input. |
| Surface extension | [`PairOver.surface_extension`](../HodgeConjecture/Correspondence/FiniteCover.lean) | For $q=1$ and chosen $I,J,\tau$, require $JI=\tau$ and $\tau^2=1$ only over $U$. Compatible composition gives the global formula $-I p^-J$, idempotence, restriction and the summand isomorphism. |
| Relative equality | [`sign_ext` · `surface_eq_sign`](../HodgeConjecture/Correspondence/SignComparison.lean) | Agreement on the open implies equality for negative outputs if target exchange fixes the kernel. For the surface formula the forward incidence must intertwine the involutions. |
| Separate split test | [`RulingIncidence.gram` · `normalized` · `columns` · `of_pairing` · `surface_pairing` · `surface_action`](INCIDENCE.md) | Checks the two-point Chow algebra, ruling columns and singular evaluations in the research environment at `cd3501fdf1a100e59eb57b2bb77d32f954801288`. The pairing matrix on the split model is supplied explicitly. |

The [written proof](FINITE-COVER.md) uses refined diagonal composition, the maximal-plane scheme, the intersection numbers and the geometric action on boundary cycles. Lean still needs these constructions, their restriction laws and the Betti comparison for the family. The motive in the formal argument is a summand of the supplied category. A general realization functor and the existence of detecting families for arbitrary residual classes remain open.

## §11 · From projection degrees to the collapse

[Derivation and reproduction command](INCIDENCE.md) · [Audit](rulings/VerifyRulings.lean)

All entries use the namespace `HodgeConjecture.RulingDegree`. The [separate runner](rulings/check.py) uses the public research library at `cd3501fdf1a100e59eb57b2bb77d32f954801288`. The algebraic calculation uses rational coefficients over a field $k$, with $k$ in Lean's `Type` for the two Boolean labels. The homology comparison is over $\mathbf C$.

| Step | Checked Lean declarations | Hypotheses and scope |
|---|---|---|
| Descent | [`killsPrincipal_fst` · `killsPrincipal_snd` · `d₁_class` · `d₂_class`](rulings/RulingPairing.lean) | Both projection degrees on arbitrary divisor cycles descend through the actual span of principal relations. The first uses the weighted degree over the generic residue field, the second uses symmetry. |
| Pairing | [`fst_first` · `fst_second` · `snd_first` · `snd_second` · `reconstruct` · `degrees` · `pairing_unique` · `pairing_nondegenerate` · `signed_square`](rulings/RulingPairing.lean) | The projections contract opposite fibers. Affine localization gives generation. The two readings give a linear equivalence with $\mathbf Q^2$ and determine the pairing with signed square $-2$. |
| Mixed classes | [`mixed_square` · `mixedIso` · `pack_eq` · `signed_trace`](rulings/RulingIncidence.lean) | The coproduct is a model of the fiber product with the split pair of points. Sum of closed pushforwards gives the columns. Their signed class has zero finite pushforward. |
| (15) | [`composite` · `unsigned_gram` · `signed_gram` · `composite_action` · `retraction_forward` · `forward_retraction`](rulings/RulingIncidence.lean) | Assemble the four pairing degrees into a Chow class on the sheet square. The two Gram classes are $F$ and $-4p^-$. The action of every such composite is the composite of the two maps. |
| Correction | [`correction_eq` · `correction_signed` · `correction_hyperplane` · `correction_idem`](rulings/RulingIncidence.lean) | The normalized fold fixes the signed class, kills the ruling sum and is idempotent on divisor Chow. |
| Comparison | [`pairing_evaluation` · `graph_pairing` · `correction_is_sign` · `correction_formula` · `correction_remainder`](rulings/RulingKernel.lean) | Over $\mathbf C$ the pairing agrees with singular evaluation under the ruling identification. The correction equals half the difference between identity and scheme exchange pushforward. The remainder evaluates to zero on the conjugation graph. |
| (16) | [`projector_apply` · `projector_idempotent` · `realize_signed` · `commutes` · `kernel_eq_projected` · `projected_images`](rulings/RulingKernel.lean) | The kernel of homological specialization to the cone equals both the monodromy sign image and the realized image of this Chow projector. Every kernel element lifts by the signed ruling difference. |

The [classical projection formula](https://stacks.math.columbia.edu/tag/0AYA) identifies the pairing with ordinary intersection degree in the written proof. A general refined-intersection construction in Lean, the identification of its composite with these four degrees, and the passage from a split surface to an arbitrary family remain separate.

## §12 · Descending the ruling pairing

[Manuscript](realization-square.pdf#page=12) · [Geometric comparison](FINITE-COVER.md#generic-tests-on-the-cover-square) · [Split model](INCIDENCE.md#descent-of-the-two-degree-tables)

Let $S$ be Noetherian and locally of finite type over $k$, with $\delta(s)=\operatorname{trdeg}_k\kappa(s)\le m$. Let $T\to S$ be finite and $W=T\times_S T$. At each $s$ of degree $m$, choose a field over $\kappa(s)$ and two distinct points over this field whose sections cover the underlying points of the extended fiber. An $S$-endomorphism $\tau$ of $T$ must exchange these points. The hypotheses allow different splitting fields, coincident images in $T$, ramification in lower degree and an empty set of top points. Write $H=\mathrm{CH}_m(W)_{\mathbf Q}$. The declarations below use `SchemeCycles` for cycles and `Incidence` for correspondences.

| Step | Checked Lean declarations | Hypotheses and scope |
|---|---|---|
| Top Chow | [`TopChow.relations_eq_bot` · `classEquiv` · `coordinates` · `atPoint_class` · `ext`](../HodgeConjecture/Cycles/TopCoordinates.lean) | On any Noetherian scheme with grading bounded by $m$, the cycle map in degree $m$ is an isomorphism. Coordinates on the finite set of degree-$m$ integral supports are unrestricted. |
| Pairs | [`GeometricFiberPoints.mem_range_iff`](../HodgeConjecture/Cycles/GeometricFiberPoints.lean) · [`DoubleFiber.cover`](../HodgeConjecture/Cycles/DoubleFiber.lean) · [`Sheets.exhaustive` · `RulingCover.ext`](../HodgeConjecture/Correspondence/GenericSheets.lean) | Every point of $W$ of degree $m$ occurs as the image of an ordered pair. All four readings over every top point jointly detect equality in $H$. |
| Graphs | [`GraphPoint.mem_iff`](../HodgeConjecture/Cycles/GraphPoint.lean) · [`Sheets.mem_graph` · `RulingCover.entry_diagonal` · `entry_exchange`](../HodgeConjecture/Correspondence/GenericSheets.lean) | Test the two field-valued morphisms. The reduced diagonal and exchange graph have entries $[i=j]$ and $[i\ne j]$. |
| (17) | [`RulingCover.descent_iff` · `compatible_of_exchange` · `entry_descend`](../HodgeConjecture/Correspondence/SheetDescent.lean) | A table comes from a unique class in $H$ iff entries with the same image point in $W$ agree. Simultaneous exchange invariance suffices. |
| (18), cover | [`RulingCover.entry_convolution` · `product` · `associative` · `exchange_square` · `complementary` · `convolution_eq`](../HodgeConjecture/Correspondence/CoverConvolution.lean) | Bilinear convolution on $H$ uses the two possible middle maps. The reduced diagonal is the unit. Both projectors are idempotent, both cross products vanish and their sum is the unit. The product is independent of the splitting for a fixed $\tau$. |
| Graph action | [`RulingCover.pushFirst` · `exchange_push`](../HodgeConjecture/Correspondence/ExchangePushforward.lean) | Assuming $\tau^2=1$ on $T$, the actual finite pushforward by $\tau\times 1$ on homogeneous cycles gives left exchange convolution in diagram order. |
| (18), degrees | [`RulingDegree.unsignedGram_eq` · `signedGram_eq` · `represents_unsigned_iff` · `represents_signed_iff` · `normalized`](rulings/RulingFamily.lean) | The separate §11 check applies both split degree rules over the chosen fields in Lean's `Type`. The unique classes on $W$ are $F$ and $-4p^-$. The normalized signed class is idempotent. |
| Family summand | [`PairOver.exchange_of_pushforward` · `exchange_laws` · `surface_of_generic`](../HodgeConjecture/Correspondence/GenericIncidence.lean) | For $q=1$, supply a composition on the four relative Chow groups, $I,J$, the source flip for $CF$ and the unsigned entries of $JI$. Then the unit is $\Delta$, $F^2=\Delta$, $JI=F$, $p^-$ and $-I p^- J$ are idempotents and their Karoubi summands are isomorphic. |

The coefficient construction uses **reduced** graph cycles. The identification with fundamental multiplicities and flat generic restriction needs geometric hypotheses such as the smooth base and generically étale cover of §10. For the family one still needs the relative composition, its graph formula and the generic intersection comparison for the chosen incidences. No detection or lifting theorem for arbitrary Hodge directions follows from this example.

## §13 · Moving the return incidence

[Manuscript](realization-square.pdf#page=13) · [Calculation on the total space](FINITE-COVER.md#moving-the-return-incidence)

All rows are in the default build. Use `Incidence.RulingEquations`, `Incidence.MovedRuling`, `Incidence.RulingMove`, `SchemeCycles`, `SchemeCycles.TopChow` and `Incidence.PairOver` under `HodgeConjecture`. Write $B=R[x,y,z]/(z^2-f-xy)$ and $C=R[v]/(v^2-f)$ over a commutative ring $R$. For the move on $X\times_S T$, put $t=x_3$, $a=z-wt$ and $b=z+wt$ in local frames.

| Step | Checked Lean declarations | Hypotheses and scope |
|---|---|---|
| Lines over the cover | [`ab_eq_xy` · `restrictLeft_surjective` · `restrictRight_surjective` · `ker_restrictLeft` · `ker_restrictRight` · `isPrime_leftLine` · `isPrime_rightLine`](../HodgeConjecture/Correspondence/PrimeLines.lean) | On $t=1$ with $f=w^2$, the quotients by $(x,z-w)$ and $(y,z+w)$ are polynomial rings in the remaining coordinate. Both ideals are prime over a domain, including $w=0$. |
| Chart fractions | [`ideal_identity` · `Chart.ofLines` · `Chart.balanced` · `Chart.ratio_germ` · `Chart.ratio_eq`](../HodgeConjecture/Correspondence/RulingRatio.lean) | Give a nonempty affine open with $ab=xy$, the two ideals $(a,x),(y,b)$ and $a,y$ nonzero. The sections give $y(a,x)=a(y,b)$ and a rational function on an integral ambient scheme. Cross multiplication on the overlap suffices for agreement. The line constructor uses a ring equivalence identifying the two kernels. |
| Signed order | [`length_quotient_principal_mul` · `localOrder_ideal_ratio`](../HodgeConjecture/Correspondence/IdealOrder.lean) · [`primeGerm_self` · `primeGerm_eq_top` · `primeGerm_length`](../HodgeConjecture/Correspondence/PrimeGerm.lean) | In a Noetherian domain of dimension at most one, $yH=aK$ and finite colength give $\operatorname{ord}(a/y)=\ell(R/H)-\ell(R/K)$ for nonzero $a,y$. At the generic point of an equal-degree integral support the quotient length is one for the same support and zero otherwise. |
| Principal move | [`ambient_divisor_relation` · `primeClass_eq_of_divisor`](../HodgeConjecture/Correspondence/PrincipalMove.lean) · [`Covers` · `order` · `divisor` · `chow`](../HodgeConjecture/Correspondence/RulingDivisor.lean) | On an integral Noetherian scheme with a dimension function, take prime divisors $I^t,J$. Require a reference chart and a compatible chart around every prime divisor's generic point. Then $\operatorname{div}(a/y)=[I^t]-[J]$ integrally and the single-support classes coincide in rational Chow. |
| Geometric transpose | [`fundamental_integral` · `closedClass_eq_primeClass`](../HodgeConjecture/Correspondence/PrimePush.lean) · [`closedClass_eq` · `transposed` · `transposed_bound` · `returning_eq_transpose`](../HodgeConjecture/Correspondence/RulingTranspose.lean) | For a `PairOver` on a Noetherian base locally of finite type over a field, take integral Noetherian sources of closed incidences with degrees bounded by $m+1$. Assume the return product integral of generic degree $m+2$, both image supports of codimension one and the preceding chart data. The push for $J$ equals the push for $I$ after exchanging the factors. No composition law is used. |
| Equations | [`coordinate_equations` · `coordinate_labels` · `ker_left` · `ker_right` · `ker_zeroSection` · `x_regular` · `y_regular` · `left_y_regular`](../HodgeConjecture/Correspondence/RulingEquations.lean) | The two quotients of $B$ cut out $x=0$ and $y=0$. Both elements are regular and $y$ stays regular modulo $x$. |
| Intersection | [`right_resolution` · `restrict_multiplication` · `restricted_resolution` · `ker_intersection` · `koszul_resolution`](../HodgeConjecture/Correspondence/RulingIntersection.lean) | The resolution for $y=0$ stays exact after restriction. The augmented Koszul sequence $0\to B\to B^2\to B\to C\to0$ is exact. |
| Scheme square | [`ring_square` · `square` · `swap_square` · `outer_graph` · `outer_closed`](../HodgeConjecture/Correspondence/MovedRuling.lean) | The affine fiber product is $\operatorname{Spec} C$. The outer map is the graph of $v\mapsto -v$ as a scheme morphism, even with nilpotents. |
| Gluing | [`last_unit` · `Chart` · `Chart.identify` · `first_iso` · `second_eq`](../HodgeConjecture/Correspondence/RulingCharts.lean) | The last homogeneous coordinate is a unit at a meeting. Given the two local maps, their cartesian square, the label equations and local deck action on a cover of $T$, the first projection $Z\to T$ is an isomorphism. The second is the first followed by exchange. |
| Multiplicities | [`stalk_length` · `fundamental_eq` · `pushReduced_val`](../HodgeConjecture/Correspondence/TopMultiplicity.lean) · [`pushReduced_eq` · `pushReduced_exchange`](../HodgeConjecture/Correspondence/GraphImage.lean) | On a reduced Noetherian source with grading bounded by $m$, the degree-$m$ fundamental cycle has generic stalk lengths one. A closed immersion contributes residue degree one on each image component. |
| (19), image | [`graph_factor` · `affine_image` · `imageClass_eq` · `image_representative` · `image_exchange`](../HodgeConjecture/Correspondence/RulingImage.lean) | For a finite cover over a Noetherian base locally of finite type over a field with grading bounded by $m$, the reduced image class is the reduced graph. This precedes the choice of generic sheets. Reducedness of $T$ identifies the pushed representative with the push of the fundamental cycle of $Z$. |
| (19), product | [`closedClass` · `endpoints` · `movedProduct_eq` · `outgoing` · `returning` · `surface_of_moved`](../HodgeConjecture/Correspondence/MovedIncidence.lean) | With the §12 cover data, reduced $T$ and the charts on the fiber product of two incidences, the push of its fundamental cycle is $F$. For $I,J$ use reduced Noetherian sources embedded as closed subschemes in the mixed products with grading bounded by $m+1$. The summand theorem requires a composition law, its exchange action and the proper-intersection formula for this pair. |

**Scope.** The computed product is attached to these representatives. Lean still needs the projective charts of §9 and the graph and proper-intersection rules for a relative composition descending through rational equivalence. The chart hypotheses for moving the transpose concern divisors on the return product. The charts computing the meeting concern the fiber product over $X$. Only the latter enter `surface_of_moved`.

## Verification and limits

[Challenge](../Challenge.lean) states the five [configured targets](../comparator.json) using Mathlib alone. [Solution](../Solution.lean) exports the proofs. The image and coverage statements unpack the square into two idempotents and their commuting equation.

| Compared declaration | Manuscript | Proof |
|---|---|---|
| `RS.commutes_iff_offDiagonal` | (2) | [Off-diagonal blocks](../HodgeConjecture/LinearAlgebra/RealizationSquare.lean) |
| `RS.map_range_of_commutes` | (1) | [Application of `RS.map_range`](../Solution.lean) |
| `RS.coverage_iff_of_commutes` | (3)–(4), Theorem 1 | [Application of `RS.coverage_iff`](../Solution.lean) |
| `RS.exists_projected_lift` | Linear lift in Theorem 2 | [Choice of section](../HodgeConjecture/LinearAlgebra/ProjectedLift.lean) |
| `Specialization.descent` | Dual argument in §4 | [Invariant tests](../Solution.lean) |

Only the five Challenge statements contain deliberate proof placeholders. The audit checks their exact types in separate environments and permits only `propext`, `Classical.choice` and `Quot.sound` in the proofs. It separately checks the geometric application, including the route from `LD.specialization` through `LD.SupportSquare.ker_eq_map` to `RS.map_range`. The five exported linear proofs passed local kernel replay. The sandboxed Linux Comparator run remains pending.

Constructing the missing local and period data, verifying classical normalization and supplying the pure comparison remain open in general. No step assumes a geometric monodromy action or constructs a correspondence inducing the chosen linear section.

Run `lake build` and `lake env lean Verify.lean` from the repository root. To rebuild the PDF from `paper/` run `latexmk -pdf -jobname=realization-square main.tex`.
