# 定理 1.4 的证明导读

从 [Theorem14.lean](KacChapterSeven/Theorem14.lean) 的 `theorem_1_4_verified` 可以进入三条证明。它直接使用 [例一](KacChapterSeven/ExampleOne.lean)、[例二](KacChapterSeven/ExampleTwo.lean) 和 [例三](KacChapterSeven/ExampleThree.lean) 的无条件定理。正式陈述见 [PaperStatements.lean](KacChapterSeven/PaperStatements.lean)。每个例子都使用指定系数律的无限乘积测度。

下文约定 μ = 1/π，d 为前三个项目中满足 Kac 大偏差率函数 J(d) = 1 的临界值。代码中序列从 0 起算。第一个和第三个例子的第 s 层对应代码下标 s−1。例二第 k 簇的普通层数为 k，代码以 k−1 索引该簇，再加一层平衡均值。

## 共同结论

- [Escape.lean](KacChapterSeven/Escape.lean) 中的 `escape_in_probability` 对任意二阶矩无穷的独立同分布系数成立。对每个固定 K，前 m 个系数的和除以 √m 后落在 [−K,K] 的概率趋于 0。
- [CouplingObstruction.lean](KacChapterSeven/CouplingObstruction.lean) 证明高斯耦合的误差超过任一固定阈值的概率趋于 1。即便允许各个块长使用不同耦合，这一障碍仍成立。
- [PressureFormula.lean](KacChapterSeven/PressureFormula.lean) 证明压力函数公式（C.6）。[EndpointMargins.lean](KacChapterSeven/EndpointMargins.lean) 给出（C.7）的严格余量，并证明存在 c > d，满足 hJ(c) < 1 及例一要求的 10⁻⁸ 增益。此处 h = 32000/32001。

## 例一 · 向外移动

[OutwardLaw.lean](KacChapterSeven/OutwardLaw.lean) 证明指定混合分布经归一化、中心化后绝对连续，均值为零，一阶绝对矩有限且二阶矩无限。

[OutwardExterior.lean](KacChapterSeven/OutwardExterior.lean) 的 `outward_no_exterior` 无条件证明几乎必然有无穷多个次数满足 N(fₙ, {|x| > 1}) = 0。因此 `outward_exterior_liminf` 给出外区间归一化根数下极限为 0。证明对截断后的系数用最大不等式，对余项用一阶矩控制，再利用互斥的首项占优事件、Abel 求和以及柱集近似。

[OutwardPositive.lean](KacChapterSeven/OutwardPositive.lean) 的 `outward_positive_exterior` 把无外根和正半内区间的结论放在同一子列上。几乎必然，对任意 ε > 0，任意晚都可以找到次数 n，使得外根数为零且 [0,1] 上的根数至多为 ε log n。证明分三步。

- [OutwardSelections.lean](KacChapterSeven/OutwardSelections.lean) 在最高项出现之前限制所有系数的大小。[OutwardDrift.lean](KacChapterSeven/OutwardDrift.lean) 和 [OutwardOffset.lean](KacChapterSeven/OutwardOffset.lean) 证明截断后的均值为负，并控制长部分和。
- [OutwardOneRoot.lean](KacChapterSeven/OutwardOneRoot.lean) 通过 Abel 求和比较两个假设的零点，证明靠近 1 的区间 [1−a⁻¹⁰,1] 至多有一个实根，其中 a 是当前层尺度。
- [OutwardDensity.lean](KacChapterSeven/OutwardDensity.lean) 和 [OutwardBody.lean](KacChapterSeven/OutwardBody.lean) 利用密度界、取样点及解析圆盘估计，证明 [0,1−a⁻¹⁰] 的根数为 O((log a)²)。

[OutwardLiminf.lean](KacChapterSeven/OutwardLiminf.lean) 的 `outward_liminf` 无条件证明几乎必然全实轴根数除以 log n 的下极限至多为 1/(2π)。`lower_window_estimate` 证明无外根、正半内区间根数少和全实轴根数少可以在同一次数实现。负半区间的估计采用以下步骤。

- [Taper.lean](KacChapterSeven/Taper.lean) 用 Rolle 定理消去最高项，引入权重 1−j/n。[TaperedBody.lean](KacChapterSeven/TaperedBody.lean) 用取样和解析圆盘估计处理靠近原点的区间。
- [SignedControl.lean](KacChapterSeven/SignedControl.lean) 的 `signed_triangular_control` 对随 n 变化的截断分布构造高斯耦合，一次控制所有子区间上带正负号的部分和。[LastZone.lean](KacChapterSeven/LastZone.lean) 使用带权高斯和的方差下界、取值集中概率界和有限个圆盘覆盖，证明 −1 附近的根数误差除以 log n 后依概率趋于零。
- [CoreApproximation.lean](KacChapterSeven/CoreApproximation.lean) 控制中间区间的函数及一阶导数误差。[CoreStability.lean](KacChapterSeven/CoreStability.lean) 将多项式零点数与高斯过程零点数比较。[NegativeHalf.lean](KacChapterSeven/NegativeHalf.lean) 的 `negative_half_estimate` 合并三段，给出 C.1.1 的单次数估计。

[ExampleOne.lean](KacChapterSeven/ExampleOne.lean) 中的 `example_one_verified : ExampleOne` 给出定理 1.4(i) 的无条件证明。`outward_whole_upper` 证明几乎必然有无穷多个 n 满足全实轴根数除以 log n 严格大于 1/π + d + 10⁻⁸。此处用无穷多次超过阈值来表述上界外移，允许归一化根数没有有限上界。上端点和下端点分别取子列。

- [TrialTilt.lean](KacChapterSeven/TrialTilt.lean) 和 [RecoveredCount.lean](KacChapterSeven/RecoveredCount.lean) 证明 C.1.2 所用的次数选择。先在缩短的窗口上用高斯过程选取次数，再证明满足加权误差条件的系数替换保留所需的根数下界。
- [Dominance.lean](KacChapterSeven/Dominance.lean)、[SwitchEstimate.lean](KacChapterSeven/SwitchEstimate.lean) 和 [RestoredFlip.lean](KacChapterSeven/RestoredFlip.lean) 用独立指数随机变量和随机符号恢复对称重尾。相邻网格点上的函数值异号的概率至少为 0.00049965。
- [GridRoots.lean](KacChapterSeven/GridRoots.lean) 用开区间上的介值定理计根，并合并正负两侧和正反两种系数顺序。[SimultaneousMarks.lean](KacChapterSeven/SimultaneousMarks.lean) 证明在满足条件的背景上，变号数超过网格边数的 0.0019982 倍且两种顺序都保留原窗口估计的概率至少为 8 × 10⁻⁸。网格边数按单侧单种顺序计算。
- [MarkJacobian.lean](KacChapterSeven/MarkJacobian.lean) 计算换元公式。[SharedSimulation.lean](KacChapterSeven/SharedSimulation.lean) 给出辅助分布与论文分布的共有质量下界。[LayerLoss.lean](KacChapterSeven/LayerLoss.lean) 证明前 2K 个系数的总概率误差趋于零。[ModelTransfer.lean](KacChapterSeven/ModelTransfer.lean) 由此得到任意有限坐标柱集上的概率界，再用柱集递归论证得到几乎必然的结论。

## 例二 · 向内移动

[ExampleTwo.lean](KacChapterSeven/ExampleTwo.lean) 中的 `example_two_verified : ExampleTwo` 证明，对所有充分大的 L，递推参数存在，且任意满足递推的参数都给出几乎必然成立的严格端点界

\[
\frac{1}{\pi}<\liminf_{n\to\infty}\frac{R_n}{\log n}
\leq \limsup_{n\to\infty}\frac{R_n}{\log n}<\frac{1}{\pi}+d.
\]

这里的 L 是渐近量词。下文各项估计中的显式门槛只用于对应步骤。

[InwardConstruction.lean](KacChapterSeven/InwardConstruction.lean) 证明参数递推有解。[InwardLaw.lean](KacChapterSeven/InwardLaw.lean) 证明当 L ≥ 30 时，随机级数几乎必然绝对收敛，系数分布具有所要求的全部矩与绝对连续性。这个数值门槛仅用于构造的分布性质。

[InwardChernoff.lean](KacChapterSeven/InwardChernoff.lean) 证明单次数的外根尾概率不超过内根尾概率，并分别选取小倾斜参数和临界倾斜参数。[InwardTails.lean](KacChapterSeven/InwardTails.lean) 与 [InwardReduction.lean](KacChapterSeven/InwardReduction.lean) 证明从单次数估计到（C.33）、（C.34）及严格端点不等式的推导。

[InwardOscillation.lean](KacChapterSeven/InwardOscillation.lean) 的 `inward_count_increment` 无条件证明，几乎必然当 2ᵛ ≤ n ≤ 2ᵛ⁺¹ 时，内根数相对于次数 2ᵛ 的变化一致为 o(log 2ᵛ)。[InwardStability.lean](KacChapterSeven/InwardStability.lean) 控制内区间中部，[EndpointProbability.lean](KacChapterSeven/EndpointProbability.lean) 与 [ShrinkingStrips.lean](KacChapterSeven/ShrinkingStrips.lean) 控制两侧的小区间。结合上尾界即可得到归一化的 `DyadicOscillation`。

[FirstMark.lean](KacChapterSeven/FirstMark.lean) 和 [MarkParity.lean](KacChapterSeven/MarkParity.lean) 证明每层第一个标记的位置有几何分布，相邻层首个标记同奇偶的概率至少为 1/2。[OrdinaryLayers.lean](KacChapterSeven/OrdinaryLayers.lean) 证明在每层失败概率至多为 0.037、好事件只使用当前簇的条件下，保留的相邻层对平均贡献至少 1.352 次符号变化，几乎必然沿二进次数最终至少有 1.34ρ log n 个此类证据。证明包括独立分簇、保留层对的数量、Hoeffding 不等式及 Borel–Cantelli 引理。

[SignTransfer.lean](KacChapterSeven/SignTransfer.lean) 用开区间上的介值定理将这些符号变化转换为互异的根，并与剩余区域内的根相加。[MarkTable.lean](KacChapterSeven/MarkTable.lean) 将按层和按次数的两种随机表示放在同一概率空间上。

[GapReduction.lean](KacChapterSeven/GapReduction.lean) 的 `ordinary_outside_gaps` **无条件证明了 C.2.2 的实根下界**。对任意满足递推的参数且 L ≥ 10¹²，几乎必然沿二进次数最终在间隙外有至少 1.34ρ log n 个内根。定理 1.4(ii) 要求对充分大的 L 成立，因此这里可以采用保守的显式门槛。代码在去除所有完整间隙后计数。

- [MarkCollision.lean](KacChapterSeven/MarkCollision.lean) 证明标记间距不够的概率小于 0.035。[MarkWindow.lean](KacChapterSeven/MarkWindow.lean) 进一步将首个标记的位置加一限制在 [mᵢ/10000,10000mᵢ]。
- [OrdinaryGood.lean](KacChapterSeven/OrdinaryGood.lean) 构造簇内好事件。计入各层尾项超出预算的概率后，每层的总失败概率至多为 0.03528，满足上面的 0.037 前提。
- [ClusterPolynomial.lean](KacChapterSeven/ClusterPolynomial.lean) 证明同簇其余项的总误差至多为指定主项下界的 40%。[DeepSigns.lean](KacChapterSeven/DeepSigns.lean) 控制其余簇与截断误差，证明完整多项式保留两侧符号。
- [OrdinaryRootLower.lean](KacChapterSeven/OrdinaryRootLower.lean) 的 `ordinary_root_lower` 将符号变化给出的下界和未修剪间隙中的实际根数相加，证明它们的和不超过总内根数。

[GapLower.lean](KacChapterSeven/GapLower.lean) 无条件证明了 C.2.5 所需的间隙下界。对 L ≥ 30 和任意 c < (1−4.1ρ)/π，几乎必然所有充分大的次数 n 都有 N(fₙ, 间隙) ≥ c log n。这里采用二点特征函数比较与按间隙分组集中的证明。

- [OpenTransfer.lean](KacChapterSeven/OpenTransfer.lean) 将特征函数的显式误差界转换为开集的概率下界。[GaussianMargin.lean](KacChapterSeven/GaussianMargin.lean) 由高斯过程的零点期望与网格符号变化收敛，得到两端值远离零的异号事件。[ArrayFlip.lean](KacChapterSeven/ArrayFlip.lean) 把该界用于分布和权重均可变的有限和。
- [GapArray.lean](KacChapterSeven/GapArray.lean) 对每簇标准化系数核对矩条件及截断误差。[GapAverage.lean](KacChapterSeven/GapAverage.lean) 利用各间隙所取系数段的不相交性，合并正负两侧的符号变化数。
- [GapSign.lean](KacChapterSeven/GapSign.lean) 用最大不等式和 Abel 求和控制低次项，用系数增长和几何衰减控制高次项。[FullGaps.lean](KacChapterSeven/FullGaps.lean) 把符号变化转为互异的根，每个根只计一次。

[InwardLower.lean](KacChapterSeven/InwardLower.lean) 合并普通层和间隙两项下界，得到 `inward_dyadic_lower`，再用相邻二进次数之间的计数增量推广到所有次数。`inward_strict_lower` 无条件证明对 L ≥ 10¹² 几乎必然最终全实轴根数除以 log n 至少为 1/π + 0.03ρ。

### 例二的上界

记 T = log n，ρ = 1/(4L+4.1)。[InwardJoint.lean](KacChapterSeven/InwardJoint.lean) 将联合估计 `InwardJoint` 转为（C.32）的单次数尾界 `InwardChernoff`。联合估计的证明分别控制两个端区、间隙和普通层组。

- [AdvanceBound.lean](KacChapterSeven/AdvanceBound.lean) 给出（C.10）的同时估计。[LocalTail.lean](KacChapterSeven/LocalTail.lean) 和 [ClusterRowBound.lean](KacChapterSeven/ClusterRowBound.lean) 控制按位置截断及按完整簇截断的系数部分和。[TruncatedTable.lean](KacChapterSeven/TruncatedTable.lean) 给出（C.17）的离群标记数估计。
- [ShortAnnuli.lean](KacChapterSeven/ShortAnnuli.lean) 的 `short_annuli_tail` 证明（C.9）所需的短区间尾界。对任意给定的小常数 ε 和正指数 A，存在 δ > 0，使得在允许范围内选至多 δT/log T 个带符号的二进环带，根数总和达到 εT 的概率至多为 n⁻ᴬ。可以看过样本再选环带。证明通过高阶导数、消去异常项和独立样本的小球概率估计完成。
- [EndTail.lean](KacChapterSeven/EndTail.lean) 的 `end_regions_tail` 覆盖 C.2.4 的两个端区。以 |y| = exp(−w) 表示，范围为 w ≤ 2T⁴/n 或 w ≥ 1/(2T¹²)，另包括原点。正负两侧根数相加，正序或逆序超过 εT 的概率至多为 n⁻ᴬ。[OriginTail.lean](KacChapterSeven/OriginTail.lean) 同时删除异常大和异常小的系数，以第一个保留的系数应用 Jensen 估计。[TranslatedTail.lean](KacChapterSeven/TranslatedTail.lean) 将对数坐标平移后应用导数估计。[EndRegions.lean](KacChapterSeven/EndRegions.lean) 用少量二进环带补齐覆盖。
- [GapCoupling.lean](KacChapterSeven/GapCoupling.lean) 给出每个间隙的带符号部分和耦合。[GapSplice.lean](KacChapterSeven/GapSplice.lean) 证明拼接保留系数的独立同分布律。[AvailableMarks.lean](KacChapterSeven/AvailableMarks.lean) 标出不参与耦合的标记。[RotatedCounts.lean](KacChapterSeven/RotatedCounts.lean) 对奇偶系数作正交变换，得到相互独立的高斯参考根数。[GapExponential.lean](KacChapterSeven/GapExponential.lean) 控制这些根数的指数矩。[GapProductTilt.lean](KacChapterSeven/GapProductTilt.lean) 证明高斯根数的指数倾斜保留另一因子的分布。

- [GapTransverse.lean](KacChapterSeven/GapTransverse.lean) 和 [GapApproximation.lean](KacChapterSeven/GapApproximation.lean) 分别控制不稳定区间数和函数值、导数的同时误差。[SparseDichotomy.lean](KacChapterSeven/SparseDichotomy.lean) 处理提前出现的稀疏大项。这里令 T = log n，取间隙两端的裁剪宽度 H = T^(5/12)，利用旧项目的稀疏过渡区间覆盖和每个间隙自身的长度上界。所有被剔除的过渡区间仍满足（C.9）所需的数量限制。
- [GapComparison.lean](KacChapterSeven/GapComparison.lean) 的 `gap_comparison` 证明（C.14）所需的上界。对任意 ε > 0，两侧间隙根数比高斯参考根数多出 εT 以上的概率至多为 3n⁻⁴。参考区间放宽为整个间隙。[GapCoordinate.lean](KacChapterSeven/GapCoordinate.lean) 验证裁剪后的区间包含关系。[InteriorCover.lean](KacChapterSeven/InteriorCover.lean) 和 [GroupsReduction.lean](KacChapterSeven/GroupsReduction.lean) 控制交界区和端区。
- [OrdinaryEstimate.lean](KacChapterSeven/OrdinaryEstimate.lean) 的 `joint_of_ordinary` 把例二的联合估计化为普通层组的估计。`theorem_1_4_of_ordinary` 明确写出由该前提推出三例结论的证明。

普通层组的定义见 [OrdinaryGroups.lean](KacChapterSeven/OrdinaryGroups.lean)，每组计数与截断见 [GroupCap.lean](KacChapterSeven/GroupCap.lean)。单组估计采用以下论证。

- [GroupDeterministic.lean](KacChapterSeven/GroupDeterministic.lean) 用 Rolle 定理和符号一致的保留项控制根数。[MarkTests.lean](KacChapterSeven/MarkTests.lean) 与 [SharpGroup.lean](KacChapterSeven/SharpGroup.lean) 分别给出 C.2.6 中稀疏条件和基础阈值条件下的计数界。
- [WeightedDecay.lean](KacChapterSeven/WeightedDecay.lean) 对平移后的等距样本插值，得到（C.20）。[WeightedWindow.lean](KacChapterSeven/WeightedWindow.lean) 用平方节点插值得到一阶导数的上界，该上界与多项式次数的三次方成正比，足以证明（C.21）。
- [PeakSelection.lean](KacChapterSeven/PeakSelection.lean) 对有限个测试中心同时选点。每轮删去一个中心附近的稀疏峰值，通过标记最大值与多项式最大值之比的对数和控制步数。[PeakIsolation.lean](KacChapterSeven/PeakIsolation.lean) 用至多 p−1 个额外实线性因子逐个分离选中的振幅。
- [SecantSum.lean](KacChapterSeven/SecantSum.lean) 求和控制对数峰值的二阶差分。[LargeTest.lean](KacChapterSeven/LargeTest.lean) 用实变量导数插值证明根数过多时某个中心的所有测试同时很小。这是对（C.24）所需估计的一种实变量证明。
- [PrefixProbability.lean](KacChapterSeven/PrefixProbability.lean) 对单个振幅重新取样并逐项积分。[LargeException.lean](KacChapterSeven/LargeException.lean) 对两个符号及所有中心合并概率，保留全系数与截断误差估计 `GroupData` 作为条件。[LayerPartition.lean](KacChapterSeven/LayerPartition.lean) 证明互不重叠的层区间在这种条件估计下可获得联合概率乘积上界。

### 例二的局部估计与合并

下面按证明的依赖顺序说明 C.2.6–C.2.9 中的条件如何在指定的系数律上得到满足。

1. **标记数量和位置。** [ReferenceFamily.lean](KacChapterSeven/ReferenceFamily.lean) 与 [ReferenceBottom.lean](KacChapterSeven/ReferenceBottom.lean) 给出参考层的标记数下界。[SpacingTail.lean](KacChapterSeven/SpacingTail.lean) 控制一个位置相对其他位置的对数间距损失。[SparseBounds.lean](KacChapterSeven/SparseBounds.lean) 控制同层集中在短区间内的位置数。[MeshCoverage.lean](KacChapterSeven/MeshCoverage.lean) 在大阈值下提供覆盖网格。[WindowPrices.lean](KacChapterSeven/WindowPrices.lean) 将这些例外概率合并。
2. **两类计数估计。** 代码在 L = r^1.01 处分支，r 表示根数阈值。对 L ≥ r^1.01，[SiteAmplitude.lean](KacChapterSeven/SiteAmplitude.lean) 在同一位置合并所有可见项并给出归一化系数的上下界。[NarrowConclusion.lean](KacChapterSeven/NarrowConclusion.lean) 据此证明一般阈值及基础阈值的计数界。对 L ≤ r^1.01，[WideMesh.lean](KacChapterSeven/WideMesh.lean) 与 [WideTest.lean](KacChapterSeven/WideTest.lean) 验证网格和测试参数。[FlagCases.lean](KacChapterSeven/FlagCases.lean) 按有限个伯努利标记的取值分类，[WideConclusion.lean](KacChapterSeven/WideConclusion.lean) 在每一类中应用随机振幅估计后合并概率。分界与论文的 r = L^0.99 略有区别，两侧覆盖全部所需参数。
3. **原多项式的余项。** [LayerExpansion.lean](KacChapterSeven/LayerExpansion.lean) 将系数精确展开为先前簇的和与余下的有限个标记。[EarlyZero.lean](KacChapterSeven/EarlyZero.lean) 证明筛选因子消去提前出现的指定标记。[LayerMass.lean](KacChapterSeven/LayerMass.lean)、[OmittedTerms.lean](KacChapterSeven/OmittedTerms.lean) 与 [LayerSum.lean](KacChapterSeven/LayerSum.lean) 控制舍去的每层标记及其总贡献。[KernelVariation.lean](KacChapterSeven/KernelVariation.lean) 和 [AbelDecay.lean](KacChapterSeven/AbelDecay.lean) 将核函数的差分界与簇部分和界结合，[PrefixPrice.lean](KacChapterSeven/PrefixPrice.lean) 得到先前簇的误差上界。
4. **两类余项的最终证明。** [NarrowVerified.lean](KacChapterSeven/NarrowVerified.lean) 的 `ErrorSetup.narrow_verified` 证明 `NarrowError`，[WideVerified.lean](KacChapterSeven/WideVerified.lean) 的 `ErrorSetup.wide_verified` 证明 `WideError`，包括截去高层后额外的 exp(−r) 因子。[ExampleTwo.lean](KacChapterSeven/ExampleTwo.lean) 将两者合并为 `error_estimates` 与 `local_test_verified`。
5. **组间合并和最终端点。** [LocalTestGoal.lean](KacChapterSeven/LocalTestGoal.lean) 选择组大小和基础阈值。[FamilyEstimate.lean](KacChapterSeven/FamilyEstimate.lean) 通过不相交层窗口的联合概率和指数矩估计合并多组。[TestReduction.lean](KacChapterSeven/TestReduction.lean) 的 `ordinary_of_tests` 得到普通层估计，随后依次使用 `example_two_of_ordinary`、`example_two_of_joint` 及 [InwardReduction.lean](KacChapterSeven/InwardReduction.lean) 的 `example_two_of_estimates`，得到 `example_two_verified`。这里同时证明了归一化根数最终有界。

## 例三 · 保持极限集

[SparseDistribution.lean](KacChapterSeven/SparseDistribution.lean) 对任意满足要求的参数序列证明对称性、光滑密度、所有 0 < p < 2 阶绝对矩有限及二阶矩无限。[FiniteStage.lean](KacChapterSeven/FiniteStage.lean) 只对有限阶段调用已验证的有限二阶矩定理。

[ExampleThree.lean](KacChapterSeven/ExampleThree.lean) 中的 `example_three_verified : ExampleThree` 无条件证明定理 1.4(iii)。几乎必然，内根数除以 log n 后趋于 μ，全实轴根数除以 log n 后的极限集恰为 [μ, μ+d]。

[UniformCoupling.lean](KacChapterSeven/UniformCoupling.lean) 中的 `uniform_stage_gaussian_coupling` 给出与下一层振幅无关的块长度门槛。[UniformEndpoint.lean](KacChapterSeven/UniformEndpoint.lean) 中的 `uniform_edge_tail` 证明端点窄区间在正负两侧、正反两种顺序下都满足统一的可求和尾界。

[RemainingRegions.lean](KacChapterSeven/RemainingRegions.lean) 分解了附录 C.3 引理 C.2 在此构造上所需的统一估计。

- [UniformShallowTail.lean](KacChapterSeven/UniformShallowTail.lean) 证明 `uniform_shallow`，覆盖靠近原点的区间。
- [StageCoreMass.lean](KacChapterSeven/StageCoreMass.lean) 控制任意选取的小组短区间内的根数。[StageBlockApprox.lean](KacChapterSeven/StageBlockApprox.lean) 将系数块耦合转换成解析函数的近似。
- [UniformCentralForward.lean](KacChapterSeven/UniformCentralForward.lean) 与 [UniformCentralReverse.lean](KacChapterSeven/UniformCentralReverse.lean) 分别控制中间区间的正序根数偏差和逆序根数上尾。[ExampleThree.lean](KacChapterSeven/ExampleThree.lean) 将两者合并为 `uniform_central`，进而证明 `uniform_next_layer`。门槛在选择下一层振幅之前确定。

[VarianceSchedule.lean](KacChapterSeven/VarianceSchedule.lean) 和 [LayerReduction.lean](KacChapterSeven/LayerReduction.lean) 选择方差增量与各层振幅。[DiagonalTransfer.lean](KacChapterSeven/DiagonalTransfer.lean) 负责把有限阶段的根数结论传给无限序列，[Preservation.lean](KacChapterSeven/Preservation.lean) 同时给出区间内各点的子列和排除区间外极限的界。
