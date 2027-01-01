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
