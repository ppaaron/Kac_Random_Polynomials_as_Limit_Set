# KacChapterSeven

本项目形式化《ERDOS (27)(1)》第 7 章三个例子。正式目标是正文第 3–4 页定理 1.4 的三项结论。第 58–59 页解释三个构造，附录 C 给出技术证明。

**总定理入口为 [Theorem14.lean](KacChapterSeven/Theorem14.lean) 的 `KacChapterSeven.theorem_1_4_verified : Theorem14`。** 该定理直接合并三个例子的证明。精确命题见 [PaperStatements.lean](KacChapterSeven/PaperStatements.lean)，分布与参数见 [Laws.lean](KacChapterSeven/Laws.lean)。

令 μ = 1/π，d 满足论文中的 J(d) = 1，Rₙ 为全实轴上互异实根的个数。三种系数律都绝对连续，均值为零，一阶绝对矩有限，二阶矩无穷。以下根数结论均几乎必然成立。

| 论文位置 | 证明入口 | 结论 |
| --- | --- | --- |
| §7.1，附录 C.1 | [example_one_verified](KacChapterSeven/ExampleOne.lean) | Rₙ/log n 的下极限 ≤ μ/2，上极限 ≥ μ+d+10⁻⁸ |
| §7.2，附录 C.2 | [example_two_verified](KacChapterSeven/ExampleTwo.lean) | 对所有充分大的 L，μ < liminf Rₙ/log n ≤ limsup Rₙ/log n < μ+d |
| §7.3，附录 C.3 | [example_three_verified](KacChapterSeven/ExampleThree.lean) | 存在具有光滑对称密度且所有 0 < p < 2 阶绝对矩有限的构造。内根数除以 log n 趋于 μ，Rₙ/log n 的极限集恰为 [μ, μ+d] |

例一用任意晚仍可达到指定阈值的次数来表述上下极限不等式，允许上极限为正无穷。例二同时证明参数存在、级数几乎必然绝对收敛，以及归一化根数最终有上界。例三用同一对确定性参数序列实现分布和根数结论。

## 已验证版本

严格验证命令 `python verify.py` 已返回 0。三个例子和定理 1.4 的四项证明均直接通过类型检查，3,210 条声明的公理审计通过。四项最终定理仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

本章的 696 个文件加上总入口 `KacChapterSeven.lean` 共 697 个模块，48,852 行 Lean 源码，含空行及注释。该统计排除前三个项目的源码、类型检查、审计清单与临时文件。最后一轮严格验证重新编译了 8 个模块，复用了 689 个已验证的本章模块和 1,635 个已验证的前序模块。

## 本地验证

在本机 PowerShell 中进入本文件所在目录，运行下列命令。

```powershell
Set-Location -LiteralPath 'D:\Codex\Workspaces\2026-09-07\w-x\KacLimitSet2611\KacChapterSeven'
python verify.py
$LASTEXITCODE
```

- **通过标准**为末行 `Chapter 7: complete` 且退出码为 0。校验中若缺少主定理会返回 2，出现编译或审计错误会返回 1。报告见 [verification.json](audit/verification.json)，检查 `theorem_1_4_complete` 为真且 `open_targets`、`unexpected_axioms` 为空。
- 默认命令会核对前三个项目 1,635 份源码和编译文件的 SHA-256，复用相邻的 `KacSecondMomentLimitSet` 下的已验证模块。本项目也只复用源码、编译文件和依赖均通过校验的模块。每次都重新执行声明审计和主命题类型检查。本机已有 Mathlib 缓存，可离线验证。
- 使用 `python verify.py --fresh` 重新编译本项目全部新模块。在内存受限时可加 `--jobs 1`。开发选项 `--progress` 允许缺少主目标时返回 0，正式验收请省略它。
- 如无相邻项目编译文件，在本目录按锁文件准备 Mathlib 与全部依赖后可用 `python verify.py --rebuild-baseline`。可用 `--cache-root` 指定包含 mathlib 及其依赖的 Lake packages 目录。该模式从 `vendor/baseline` 编译前三个项目，耗时较长。
- `lake build` 只编译 Lean 库。完整性和公理审计由 `verify.py` 另行执行。本机检查使用 Lean 4.30.0-rc2 的 Windows 编译器及锁定的 Mathlib 版本。编译器版本字串按 `source/baseline-lock.json` 严格核对。

### 从源码压缩包独立重建

压缩包将本章、三个前序项目的证明源码、原稿、锁文件与验证脚本放在同一个目录下。编译产物、外部依赖、临时草稿、运行日志和验证报告均未打包。解压到较短的路径，在 Windows 上准备好 Git、Python 3 和 elan 后，进入包含 `verify.py` 的目录。首次获取依赖需要联网和足够的磁盘空间。

```powershell
lean --version
lake exe cache get
python verify.py --rebuild-baseline
$LASTEXITCODE
```

如已准备好同一版本的 Mathlib 及依赖，可跳过获取缓存的步骤，直接指定 packages 目录。本机使用的目录如下。

```powershell
python verify.py --rebuild-baseline --cache-root 'D:\llm\lean4\GeometryProject\.lake\packages'
```

重建过程会生成 `audit/verification.json` 和各模块的检查日志。这里列出的是独立重建方法，本次验收使用上面的本机校验模式。

## 从哪里阅读

| 文件 | 内容 |
| --- | --- |
| [Laws.lean](KacChapterSeven/Laws.lean) | 三个分布、参数递推、平滑性与矩条件的原始定义 |
| [PaperStatements.lean](KacChapterSeven/PaperStatements.lean) | `ExampleOne`、`ExampleTwo`、`ExampleThree`、`Theorem14` 的精确命题 |
| [ExampleOne.lean](KacChapterSeven/ExampleOne.lean) | 第一例的完整证明入口 `example_one_verified : ExampleOne` |
| [InwardLower.lean](KacChapterSeven/InwardLower.lean) | 第二例对所有充分大次数的严格下界 `inward_strict_lower` |
| [InwardJoint.lean](KacChapterSeven/InwardJoint.lean) | 第二例的条件推导。由联合估计得到单次数尾界和定理 1.4 |
| [ShortAnnuli.lean](KacChapterSeven/ShortAnnuli.lean) | 第二例对任意选取的少量二进环带证明根数上尾界 |
| [EndTail.lean](KacChapterSeven/EndTail.lean) | 附录 C.2.4 的两个端区，含正负两侧和两种顺序 |
| [GapProductTilt.lean](KacChapterSeven/GapProductTilt.lean) | 间隙中的高斯参考过程与可用标记在倾斜后的乘积结构 |
| [GapComparison.lean](KacChapterSeven/GapComparison.lean) | 附录 C.2.5 两侧间隙根数与高斯参考根数的上界比较 |
| [OrdinaryEstimate.lean](KacChapterSeven/OrdinaryEstimate.lean) | 从普通层估计到例二联合上界的推导 |
| [SharpGroup.lean](KacChapterSeven/SharpGroup.lean) | 例二普通层单组的确定性计数界 |
| [LargeException.lean](KacChapterSeven/LargeException.lean) | 大根数事件的条件概率界，含正负两侧的测试 |
| [NarrowVerified.lean](KacChapterSeven/NarrowVerified.lean) 与 [WideVerified.lean](KacChapterSeven/WideVerified.lean) | 例二两个阈值范围内的多项式余项估计 |
| [ExampleTwo.lean](KacChapterSeven/ExampleTwo.lean) | 第二例的完整证明入口 `example_two_verified : ExampleTwo` |
| [ExampleThree.lean](KacChapterSeven/ExampleThree.lean) | 第三例的完整证明入口 `example_three_verified : ExampleThree` |
| [OutwardLiminf.lean](KacChapterSeven/OutwardLiminf.lean) | 第一例的全实轴下极限 `outward_liminf` |
| [OutwardPositive.lean](KacChapterSeven/OutwardPositive.lean) | 第一例在同一子列上没有外根且正半内区间根数为 o(log n) |
| [MainTheorem.lean](KacChapterSeven/MainTheorem.lean) | 无条件的 `three_constructions`，以及带估计前提的 `theorem_1_4_of_estimates` |
| [Theorem14.lean](KacChapterSeven/Theorem14.lean) | 第七章三个例子的总定理 |
| [Statements.lean](Statements.lean) | 直接检查四个目标的证明类型、前一项目的定理 1.1 和中间结果 |
| [证明导读](PROOFS.md) | 各例的证明路线、关键引理和附录定位 |
| [验证报告](audit/verification.json) | 源码与编译文件摘要、声明依赖的公理、无条件主目标状态 |

## 验证范围

`source/manuscript.pdf` 保存所给原稿，`source/target-lock.json` 固定分布定义和定理陈述。新证明源码位于 `KacChapterSeven/`，总入口为 `KacChapterSeven.lean`。早先项目的代码在 `vendor/baseline/`，未修改原项目。

`Audit.lean` 逐项执行 `#print axioms`。只允许 Lean 的 `propext`、`Classical.choice` 和 `Quot.sound`，并检查缺失声明、编译警告和证明占位符。新增声明后可用 `python verify.py --write-audit` 刷新清单，再执行验证命令。临时开发文件和缓存均不参与证明。

验证程序另外生成并编译 [WitnessChecks.lean](audit/WitnessChecks.lean)，分别检查三例和总定理能直接赋给原定命题，保证最终结果不再要求外加的估计假设。论文与正式命题的对应关系可以对照 [所给原稿](source/manuscript.pdf) 第 3–4 页及第 58–59 页人工核对。Lean 检查的是这些命题及其证明。
