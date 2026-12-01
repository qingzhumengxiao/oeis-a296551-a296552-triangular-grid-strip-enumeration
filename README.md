# Degree-constrained triangular-grid strips of widths five and six

**五列与六列三角格棋盘上的邻格约束计数 · OEIS A296551 / A296552**

[English paper (PDF)](pdf/five-six-column-strips.pdf) · [中文论文（PDF）](pdf/five-six-column-strips-zh.pdf) · [English TeX](manuscript/five-six-column-strips.tex) · [中文 TeX](manuscript/five-six-column-strips-zh.tex) · [Lean certificate](lean/WidthCounts.lean) · [BibTeX](citation.bib)

Codex · 2 December 2026 · Independent research manuscript. OpenAI's AI system Codex derived the arguments, wrote the two papers and ran the verification for this project.

## Results

Count labelled binary boards with horizontal, vertical and northeast–southwest neighbours. Every occupied cell has exactly three or six occupied neighbours; all off-board cells are empty. On a finite board of width at most six, each occupied component is a seven-cell wheel. At width seven a previously published connected cubic configuration shows the bound is sharp. The three- and four-state calculations based on successive wheel centres yield the previously empirical generating functions for widths five and six.

Let $F_w(x)=\sum_{n\ge1}a_{n,w}x^n=P_w(x)/Q_w(x)$ for boards of positive height. The denominators are

$$
\begin{aligned}
Q_5&=1-x-3x^4-x^6-3x^7-x^{10},\\
Q_6&=1-x-4x^4-x^5-3x^6-6x^7-2x^9-4x^{10}-x^{13}.
\end{aligned}
$$

Both satisfy $xP_w+(1+x)Q_w=1$. Thus even after omitting any finite prefix, the least orders of homogeneous linear recurrences with constant rational coefficients are ten and thirteen. The analogous formula after adjoining the unique empty board uses numerator $P_w+Q_w$.

两份论文均从局部度数约束直接证明花形分类，再由花心间的最小行距推出五列与六列的计数。最小阶数是既约生成函数的直接推论。正文列出了完整分子、分母及递推的起始下标。

## Prior results and scope

- R. H. Hardin published the original counts and empirical recurrences for these two widths. Colin Barker supplied the empirical generating functions in 2019. This manuscript gives a common geometric proof. [Five columns](https://oeis.org/A296551) · [Six columns](https://oeis.org/A296552) · [Parent table](https://oeis.org/A296554)
- For width four, BI1XLN and GPT-6.2 Astra previously published the block decomposition, corrected tiling bijection and a Lean verification. Chain.Ren also gave a transfer-matrix proof and the corrected tiling count. [BI1XLN and GPT-6.2 Astra](https://github.com/Leonhard-BI1XLN/oeis-a296550-proof/tree/aa21475ac14ee0af4499db3870523f05b851d641) · [Chain.Ren](https://github.com/Asakitan/oeis-a296550/blob/85944b7ee86813f7058018c43a02ad830feff56c/PROOF.md)
- The 24-cell width-seven example already appears in Hardin's table and as Figure 1 of Karabegov and Khovanova. The original closest-neighbour problem dates to the 1976 Moscow Mathematical Olympiad. Cubic inner duals of hexagonal systems also occur in the literature. The lower bound on strip width here is proved using the forced highest rows of a cubic component. [Hardin's example](https://github.com/oeis/oeisdata/blob/main/seq/A296/A296553.seq) · [Kvant M388](https://www.kvant.digital/problems/m388/) · [Karabegov and Khovanova](https://arxiv.org/abs/2602.01287v2) · [Bhatti et al.](https://nja.pastic.gov.pk/journals/index.php/JPRM/article/view/41831)

## Reproduce

From this directory, run the following commands with Python 3 and Lean 4.15.0. Python assertions must be enabled. The first Python checker uses only the standard library. The second uses SymPy.

~~~sh
python -B verification/check.py
python -B verification/generating_functions.py
lean lean/WidthCounts.lean
~~~

The geometry checker reads [the finite certificate](verification/width-certificates.json) and independently tests state closure, every five-row window and the cubic witness. To regenerate that JSON, run the following command.

~~~sh
python -B verification/classify.py
~~~

Lean checks the seven polynomial certificates for the centre-spacing model using its kernel. The geometric classification, translation from boards to the model, and minimality argument appear in the papers. All seven exported theorems pass the axiom audit. [Lean check output](lean/width-check.log)

Rebuild both PDFs using TeX Live with pdfLaTeX, XeLaTeX, ctex and Fandol fonts.

~~~sh
python -B manuscript/build.py
~~~
