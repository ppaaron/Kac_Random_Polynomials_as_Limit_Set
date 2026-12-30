# Real roots of Kac polynomials in Lean 4

Formalizations accompanying **[The Limit Point Set of Real Roots of Random Polynomials: A Resolution of Erdős Problem 521](https://arxiv.org/abs/2611.16157v3)**

Zengjing Chen, Xiaodong Liu, Jie Peng, Hanchao Wang and Mingjian Zhang

[Paper (PDF)](https://arxiv.org/pdf/2611.16157v3) · [Main theorem in Lean](vendor/baseline/KacSecondMomentLimitSet/MainTheorem.lean#L22) · [Theorem index](#theorem-index) · [Local verification](#local-verification) · [中文导读](#中文导读)

The four Lean libraries in this repository cover the almost-sure limit set under finite variance, the random-sign case of Erdős Problem 521, earlier results under stronger moment hypotheses, and three infinite-variance constructions. `KacChapterSeven` is the name of the Lake package and of the fourth library.

## Main result

Use **one infinite sequence** of i.i.d. real coefficients to form all the polynomials $f_n(x)=\sum_{j=0}^n \xi_j x^j$. Let $R_n$ count the distinct real roots of $f_n$ and let $I_n$ count those in $[-1,1]$. Write $\mathcal C$ for the set of subsequential limits.

If the coefficients have mean zero and finite positive variance, then almost surely

$$
\frac{I_n}{\log n}\longrightarrow\frac{1}{\pi},
\qquad
\mathcal C\left(\frac{R_n}{\log n}\right)
=\left[\frac{1}{\pi},\frac{1}{\pi}+d\right].
$$

The [finite-variance theorem](vendor/baseline/KacSecondMomentLimitSet/MainTheorem.lean#L22) also gives $[0,d]$ as the limit set of $(R_n-I_n)/\log n$ on the same event. The constant $d>1/\pi$ is the [unique solution](vendor/baseline/KacSecondMomentLimitSet/PaperStatements.lean#L42) of $J(d)=1$, where the paper's rate function $J$ is [`kacRate`](vendor/baseline/KacLimitSet2611/PressureCritical.lean#L125).

For independent symmetric signs, the [specialized theorem](vendor/baseline/KacLimitSet2611/KacSymmetricSignLimits.lean#L50) gives the entire interval. Its endpoints are distinct, so $R_n/\log n$ almost surely has no limit. This gives the negative answer to [Erdős Problem 521](https://www.erdosproblems.com/521) in the random-sign model.

## Theorem index

References follow [arXiv:2611.16157v3](https://arxiv.org/abs/2611.16157v3). Some Lean names retain the numbering of earlier manuscripts. For example, `KacSecondMomentLimitSet.PaperTheorem11` combines the conclusions of v3 Theorems 1.1 and 1.2.

| Paper | Lean entry point | What the statement gives |
| --- | --- | --- |
| Theorem 1.1, Section 3 | [`second_moment_inner_strong_law`](vendor/baseline/KacSecondMomentLimitSet/SecondMomentInnerStrongLaw.lean) | The inner strong law for standardized coefficients. |
| Theorem 1.2, Sections 4–6 | [`second_moment_exterior_limit_set`](vendor/baseline/KacSecondMomentLimitSet/SecondMomentExteriorLimitSet.lean) | The exterior limit interval from the upper bound and the attainable cluster points. |
| Theorems 1.1–1.2 | [`finite_second_moment_limit_sets`](vendor/baseline/KacSecondMomentLimitSet/MainTheorem.lean#L22) | The inner law and both limit intervals for arbitrary finite positive variance. |
| Corollary 1.3 | [`iidKac_symmetric_sign_limit_intervals`](vendor/baseline/KacLimitSet2611/KacSymmetricSignLimits.lean#L50) | The stronger interval statement for symmetric signs, implying nonconvergence. |
| Theorem 1.4, Section 7 and Appendix C | [`theorem_1_4_verified`](KacChapterSeven/Theorem14.lean#L14) | Combines the three [formal statements](KacChapterSeven/PaperStatements.lean) detailed below. |

**Reading the finite-variance proof.** The [standardized proof](vendor/baseline/KacSecondMomentLimitSet/SecondMomentFullConclusion.lean) adds the inner limit to the exterior interval. [Rescaling](vendor/baseline/KacSecondMomentLimitSet/VarianceRescaling.lean) removes the unit-variance assumption. The definitions of [root count](vendor/baseline/KacLimitSet2611/RootCounts.lean), [normalization](vendor/baseline/KacLimitSet2611/LowerLimit.lean#L14) and [`HasKacLimitInterval`](vendor/baseline/KacLimitSet2611/KacLimitIntervalTheorem.lean#L13) specify the counting convention, the two endpoints, all increasing-subsequence limits and the intersection of tail closures.

### Infinite-variance examples

All three [coefficient laws](KacChapterSeven/Laws.lean) are absolutely continuous, integrable and centered, with infinite second moment. Put $\mu=1/\pi$ and $X_n=R_n/\log n$. The following conclusions hold almost surely.

| Construction | Formalized conclusion | Proof |
| --- | --- | --- |
| (i) Outward movement | $\liminf X_n\leq\mu/2$ and $\limsup X_n\geq\mu+d+10^{-8}$. The statement uses arbitrarily late visits to allow an unbounded upper limit. | [`example_one_verified`](KacChapterSeven/ExampleOne.lean#L37) |
| (ii) Inward movement | For all sufficiently large parameters $L$, $\mu<\liminf X_n\leq\limsup X_n<\mu+d$. | [`example_two_verified`](KacChapterSeven/ExampleTwo.lean#L29) |
| (iii) Preservation | The inner strong law and the entire interval $[\mu,\mu+d]$ persist for a smooth symmetric law with finite absolute moments of every order $0<p<2$. | [`example_three_verified`](KacChapterSeven/ExampleThree.lean#L47) |

**Version and scope.** The [bundled 104-page manuscript](source/manuscript.pdf) is the earlier text pinned by the [verification lock](source/baseline-lock.json). The 106-page v3 expands parts (i) and (ii) with inner-root assertions, including a simultaneous subsequence in (i). The bundled `ExampleOne` and `ExampleTwo` state the whole-line bounds above. See also the [inner lower bound for (ii)](KacChapterSeven/InwardLower.lean#L17). This index does not claim coverage of all those additional assertions or of the exceedance-count exponent in v3 Theorem 6.1.

## Four Lean libraries

All four libraries are declared in [`lakefile.toml`](lakefile.toml). The first three are included as Lean source under [`vendor/baseline`](vendor/baseline). A separate checkout of those projects is unnecessary.

| Library | Result to start with | Modules | Lean lines |
| --- | --- | ---: | ---: |
| [`KacLimitSet2611`](vendor/baseline/KacLimitSet2611.lean) | [Exponential moment](vendor/baseline/KacLimitSet2611/KacLimitIntervalTheorem.lean#L41) and [symmetric signs](vendor/baseline/KacLimitSet2611/KacSymmetricSignLimits.lean#L50) | 652 | 63,346 |
| [`KacFiniteMomentLimitSet`](vendor/baseline/KacFiniteMomentLimitSet.lean) | [Finite absolute moment of order $2+\varepsilon$](vendor/baseline/KacFiniteMomentLimitSet/MainTheorem.lean#L30) | 595 | 42,473 |
| [`KacSecondMomentLimitSet`](vendor/baseline/KacSecondMomentLimitSet.lean) | [Finite positive variance](vendor/baseline/KacSecondMomentLimitSet/MainTheorem.lean#L22) | 388 | 22,915 |
| [`KacChapterSeven`](KacChapterSeven.lean) | [Three infinite-variance laws](KacChapterSeven/Theorem14.lean) | 697 | 48,852 |
| **Total** | | **2,332** | **177,586** |

Counts include each library's root module, comments and blank lines. They exclude the standalone check files, dependencies and generated build products.

## Local verification

Install Git and [elan](https://github.com/leanprover/elan). The repository pins [Lean 4.30.0-rc2](lean-toolchain) and [Mathlib](lake-manifest.json). Use a short checkout path on Windows. The first build needs network access for dependencies.

```sh
git clone https://github.com/ppaaron/Kac_Random_Polynomials_as_Limit_Set.git kac
cd kac
lean --version
lake exe cache get
lake build KacLimitSet2611 KacFiniteMomentLimitSet KacSecondMomentLimitSet KacChapterSeven
lake env lean Statements.lean
```

[`Statements.lean`](Statements.lean) checks the finite-variance theorem against its named proposition and checks the three examples and their conjunction. To inspect the types and axiom dependencies directly, save the following as `Check.lean` in the repository root and run `lake env lean Check.lean` after the build.

```lean
import KacLimitSet2611.KacSymmetricSignLimits
import KacFiniteMomentLimitSet.MainTheorem
import KacSecondMomentLimitSet.MainTheorem
import KacChapterSeven.Theorem14

#check KacSecondMomentLimitSet.finite_second_moment_limit_sets
#print axioms KacSecondMomentLimitSet.finite_second_moment_limit_sets
#print axioms KacSecondMomentLimitSet.d_rate_unique
#print axioms KacLimitSet2611.iidKac_symmetric_sign_limit_intervals
#print axioms KacLimitSet2611.iidKac_theorem_one_two
#print axioms KacFiniteMomentLimitSet.finite_two_add_epsilon_moment_limit_sets
#print axioms KacChapterSeven.theorem_1_4_verified
```

The six `#print axioms` commands report only `propext`, `Classical.choice` and `Quot.sound`.

### Additional audit on Windows

[`verify.py`](verify.py) uses a separate build directory and checks the exact compiler string for **64-bit Windows**. With Python 3.9+ and the pinned Mathlib cache prepared by `lake exe cache get`, a standalone checkout can rebuild all four libraries and run the chapter audit with this command.

```powershell
python verify.py --rebuild-baseline
```

The script checks the 1,635 earlier source files, the [locked definitions](source/target-lock.json), the [chapter declarations](Audit.lean) and the four [witness types](audit/WitnessChecks.lean). Success means exit code 0 and `Chapter 7: complete`. The local report is written to `audit/verification.json`. The label refers to the final chapter audit. Use `--jobs 1` to reduce peak memory. Running `python verify.py` without `--rebuild-baseline` requires matching compiled files in a sibling `KacSecondMomentLimitSet` checkout.

## 中文导读

本仓库收录论文《[随机多项式实根数的极限点集](https://arxiv.org/abs/2611.16157v3)》相关的四个 Lean 4 库。建议从[有限二阶矩总定理](vendor/baseline/KacSecondMomentLimitSet/MainTheorem.lean#L22)读起。四个库使用同一套互异实根计数定义，所有次数的多项式共用同一列独立同分布系数。

- **有限正方差**　系数均值为零时，内区间 $[-1,1]$ 的归一化根数几乎必然收敛到 $1/\pi$，外区间和全实轴的极限集分别为 $[0,d]$ 和 $[1/\pi,1/\pi+d]$。这对应 v3 的定理 1.1、1.2。[常数 $d$](vendor/baseline/KacSecondMomentLimitSet/PaperStatements.lean#L42) 满足 $d>1/\pi$ 且 $J(d)=1$。
- **Erdős 第 521 题**　[随机符号专门定理](vendor/baseline/KacLimitSet2611/KacSymmetricSignLimits.lean#L50)给出完整极限区间，从而推出推论 1.3 的几乎必然不收敛。另可查看[指数矩](vendor/baseline/KacLimitSet2611/KacLimitIntervalTheorem.lean#L41)和 [$2+\varepsilon$ 阶矩](vendor/baseline/KacFiniteMomentLimitSet/MainTheorem.lean#L30)下的结果。
- **无限方差**　[定理 1.4 的三个构造](KacChapterSeven/Theorem14.lean)分别展示全实轴极限端点向外移动、向内移动以及内区间强律和全实轴极限集同时保持。详见[精确命题](KacChapterSeven/PaperStatements.lean)和[中文证明导读](PROOFS.md)。
- **版本范围**　仓库锁定的原稿为 104 页。106 页的 v3 在前两例中补充了内根结论。这里列出的形式化范围以 Lean 命题为准，未将这些新增结论全部列为已验证，也未列入定理 6.1 的超越次数增长指数。

[本地验证](#local-verification)中第一组命令编译全部四个库。若从 GitHub 独立克隆并需要额外审计，在符合锁定编译器版本的 Windows 环境中运行 `python verify.py --rebuild-baseline`。末行 `Chapter 7: complete` 表示最后的第七章审计通过。
