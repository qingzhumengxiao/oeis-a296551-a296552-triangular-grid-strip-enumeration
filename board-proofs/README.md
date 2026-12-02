# Exact recurrences for degree-constrained triangular-grid boards of widths five and six

Lean 4.33.1 with `Std` proves the recurrences, initial values, generating-function coefficients and minimal eventual orders, starting with the literal board definitions. Run `lake build` in this directory.

A row is a binary mask with exactly five or six available positions. A black site must have three or six black neighbours among the six triangular-lattice neighbours. Sites beyond the board are white. The list `Strip.boards` enumerates every labelled board once, and `Strip.count` counts those obeying this rule. `BoardPaths.lean` proves the conversion to a boundary-state recursion. The two finite certificates in `FiveColumnBoards.lean` and `SixColumnBoards.lean` check the outgoing transitions of every row pair in the kernel. The recurrence then follows by induction at all heights. Heights start at zero, with one empty board.

The positive-height series has zero constant coefficient. For each width `generating_function_coefficients` proves its numerator-denominator identity at every coefficient. The theorem `eventual_shift_independence` proves there is no nonzero rational linear relation of lower order on any tail. Such a relation would propagate backwards because the last recurrence coefficient is one. Its first ten or thirteen coefficient equations force all the coefficients to vanish.

The empirical recurrences are due to R. H. Hardin, and the empirical generating functions to Colin Barker. The earlier geometric proof of decomposition into seven-site wheels is in the accompanying manuscript. This proof of the counting statements uses row transitions directly. Prepared with OpenAI Codex for qingzhumengxiao. [A296551](https://oeis.org/A296551) · [A296552](https://oeis.org/A296552).

## 中文说明

本项目从每个黑格恰有三个或六个黑邻格的原题定义出发。程序枚举每种行掩码，证明每块带标号棋盘恰好出现一次。宽五和宽六分别把边界压缩为 11 类和 14 类，数字中都包括一个无法合法结束的类。Lean 内核对每对行逐一检查终止条件及所有有效的后继，再用归纳得到任意高度上的递推。

两个宽度的最小递推阶分别为十和十三。即使去掉任意长的有限前缀，阶数也不会下降。证明把假设成立的有理线性关系逐项向前回推，随后由初始方程组解得所有系数均为零。两个 `generating_function_coefficients` 定理另从实际棋盘计数推出正高度生成函数的全部系数等式。几何轮形分解的手证见原论文。
