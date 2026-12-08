_Independent review by Claude Sonnet (Anthropic), 8 December 2026, of QuarticGauss/Challenge.lean against the companion paper. Written before any changes it prompts._

Method. I read Challenge.lean, the paper, README.md, formalization.yaml, comparator.json, numerics/README.md and the script. I diffed the statements of Challenge.lean and Solution.lean (identical apart from proof bodies), printed the elaborated form of `chi_a_eq` (unary minus binds weaker than `^`, so `-I ^ e` is `-(I ^ e)`; the exponents are `zpow` with integer exponent, as intended), and ran `#print axioms` on all ten theorems in Lean (only `propext`, `Classical.choice`, `Quot.sound`; `Q_odd` uses only `propext`, `Quot.sound`). I compiled the paper with pdflatex to confirm its numbering (Lemma 3.1, Prop 3.2, 4.1, 4.2, 5.1, 5.2 are as the yaml says). I recomputed in python3 every hypothesis of `reduce_first` and `reduce_second` individually on the actual Gauss sums (see below). I did not rebuild the whole project or run the comparator.

## Results table

| Paper result | Challenge theorem | Verdict | Comment |
|---|---|---|---|
| Lemma 3.1, first part: d/c + conj(d/c) = 2ad/p | `trace_div` | MATCH WITH A HARMLESS DIFFERENCE | Lean takes a, b, d real with a^2+b^2 not 0 and states 2ad/(a^2+b^2); the paper has p = a^2+b^2 and d rational. Strictly more general, same content. The nonvanishing hypothesis is exactly what division needs. The cast `((2*a*d/(a^2+b^2) : ℝ) : ℂ)` is outside the division, so real division. |
| Lemma 3.1, second part: e~(d/c) = e(2ad/p), the standard additive character at 2ad | `etilde_eq` | MATCH WITH A HARMLESS DIFFERENCE | Lean uses a, b, d integers, any p : ℕ with NeZero p and a^2+b^2 = p (not only prime), and writes e~(z) = exp(2πi(z + conj z)) with d/c = d/(a+bi) in ℂ. `ZMod.stdAddChar` of the class of 2ad is exp(2πi·val/p), so the statement is the paper's. The degenerate p = 1 is true and non-vacuous (both sides 1). The paper's "e~(d/c)" is not a defined object in Lean; the exp expression is its definition, which the paper gives. |
| Proposition 3.2 (dictionary, general chi, psi) | `dictionary` | MATCH WITH A HARMLESS DIFFERENCE | Same hypotheses: chi any `MulChar (ZMod p) ℂ`, psi any `AddChar`, 2a not 0. For p = 2 the hypothesis `2 * a ≠ 0` is never true, so the statement is vacuous there, harmless since the paper is for p ≡ 5 mod 8. `gaussSum chi psi` is Σ chi x · psi x, the paper's tau(chi, psi). The trivial character has chi(0) = 0 in Mathlib, matching the paper's convention for chi on residues, and the identity still holds. |
| Theorem B(1), second claim: tau-hat = i chi(a) g~(varpi) | `dictionary_pinned` | MATCH WITH A HARMLESS DIFFERENCE (the Lean statement is the ZMod half only) | Lean: if chi 2 = I and 2a not 0, then tau(chi, psi) = I · chi a · Σ chi x psi(2ax), for any psi. The paper's tau-hat and g~(varpi) are the same statements divided by sqrt p after the identification Σ_x chi(x) e(2ax/p) = sqrt p · g~(varpi). That identification (residues mod c represented by 0..p-1, the symbol (·/c)_4 restricted to Z is chi) is not in Lean; see required change R2. |
| Theorem B(1), first claim: g~(c) = conj(chi_c(2a)) tau(chi_c)/sqrt p | none stated about g~ | NOT IN PAPER AS STATED (Lean has only the ZMod statement `dictionary`) | There are no definitions of g~ or the residue symbol in Lean, so the Gaussian-integer side of the dictionary cannot be a Challenge theorem. The yaml fidelity note says this honestly; the abstract, Section 7 and yaml scope do not (R1, R2). |
| Proposition 4.2: p ≡ 5 mod 8 and Q odd | `Q_odd` | MATCH WITH A HARMLESS DIFFERENCE | Hypotheses a % 4 = 3, b % 8 = 6 over ℤ (negative a, b allowed; p need not be prime). Conclusion (a^2+b^2) % 8 = 5 and ((a^2+b^2-1)/4) % 2 = 1. The integer division is exact because a^2+b^2 ≡ 5 mod 8, so no flooring issue; a^2+b^2-1 ≥ 4 so no negative-numerator issue. Hypotheses are satisfiable (a = 3, b = 6; a = -1, b = -2 gives p = 5). |
| Proposition 4.2: -i^{(a^2-1)/4} = i^{Q+1} | `chi_a_eq` | MATCH | Exponents are ℤ-valued, a^2-1 ≥ 0 and divisible by 8, (a^2+b^2-1)/4 exact, so no truncation. `-I ^ e` is -(I^e) as intended. Satisfiable: a = 3, b = 6 gives both sides equal 1 (LHS -I^2 = 1; Q = 11 and RHS I^12 = 1). |
| Proposition 4.2: value 1 for a ≡ 3, -1 for a ≡ 7 mod 8 | `chi_a_value` | MATCH | Checked by hand: a = 3 gives -I^2 = 1, a = 7 gives -I^12 = -1. Both implications are non-vacuous. |
| Proposition 4.2: i^Q = i eta(p), eta(p) = (-1)^{(p-5)/8} | `I_pow_Q` | MATCH WITH A HARMLESS DIFFERENCE | p is an integer with p % 8 = 5 (not nec. positive or prime); exponents (p-1)/4 and (p-5)/8 are exact. Checked p = -3: I^(-1) = -I = I·(-1)^(-1). Base `-1` is ℂ via the product with I. |
| Proposition 5.1 (first class-sum identity) | `reduce_first` | MATCH WITH A HARMLESS DIFFERENCE | Hypotheses are exactly those of the paper's Prop 5.1, and each is what Section 5 derives (details below). Differences: the paper says u ≠ 0 and Lean omits it (the proof never uses it; the identity is algebraic, so the paper's assumption is superfluous); Lean takes n : ℤ and `u ^ n` as zpow. The paper's chi_b^4 = 1 is the same as Lean's `hχ`. |
| Proposition 5.2 (second class-sum identity) | `reduce_second` | MATCH WITH A HARMLESS DIFFERENCE | As above, no u ≠ 0 in Lean. LHS is `(((-1)^k * (τ*u^n).re : ℝ) : ℂ)`; the cast is of the real product, so (-1)^k is the real sign, matching eta(p) = (-1)^k with k = (p-5)/8 (this identification of k with (p-5)/8 is Prop 4.2 and is not part of the Lean statement, which has k free). |
| Theorem A (both identities, with g~ over c in {varpi, varpi-bar}) | none | NOT IN PAPER AS A CHALLENGE THEOREM | Theorem A is the assembly of Props 5.1, 5.2 with Theorem B and the two rules; the paper and yaml scope say it is not formalized. The yaml alignment nevertheless lists "Theorem A, first/second identity" as the source of `reduce_first` and `reduce_second` (R3). |
| Proposition 4.1, chi(a) = -i^{(a^2-1)/4} | none | NOT FORMALIZED (stated as such) | Correct in the paper; see Paper section. |

### reduce_first and reduce_second: hypotheses versus Section 5

Notation: Q = 2k+1, tau = tau-hat, u = J-hat, g1 = g~(varpi), gmi = g~(-i, varpi), gnu = g~(nu_b, varpi), g8 = g~(8 nu_b, varpi), gnub = g~(nu_b, varpi-bar), g8b = g~(8 nu_b, varpi-bar), gm1 = g~(-1, varpi), g1b = g~(1, varpi-bar).

- `hdict : τ = I * I^(2k+1+1) * g1`. This is Theorem B(1) (tau-hat = i chi(a) g~(varpi)) with chi(a) = i^{Q+1} (Theorem B(2)). Correct.
- `htw1 : gmi = conj((-1)^(2k+1) * I^(2k+1)) * g1`. Twist rule with r = -i, nu = 1: g~(-i, c) = conj((-i/c)_4) g~(1, c), and (-i/varpi)_4 = (-1/varpi)(i/varpi) = (-1)^Q i^Q. Correct. (Derivation of the twist rule rechecked: substitute d = r^{-1} d', (r^{-1}d'/c) = conj((r/c))(d'/c).)
- `htw2 : gν = conj(χb^3) * gmi`. Twist with r = b^3, nu = -i: g~(-i b^3) = conj((b^3/varpi)) g~(-i), with (b^3/varpi)_4 = chi(b)^3 for rational b. Correct (b prime to p needed, in the paper).
- `htw3 : g8 = conj(I^3) * gν`. Twist with r = 8, (8/varpi)_4 = chi(2)^3 = i^3. Correct.
- `hbar : gνb = conj gν`. Conjugation rule g~(nu, c-bar) = conj(g~(-nu-bar, c)) at nu = nu_b = -i b^3, where -conj(nu_b) = -(i b^3) = nu_b. Correct; Lean records only this instance of the rule, as the paper does.
- `htw4 : g8b = conj((-I)^3) * gνb`. Twist with r = 8 at c = varpi-bar, (8/varpi-bar)_4 = conj((8/varpi)) = (-i)^3. Correct.
- `reduce_second`: `hdict` as above; `htw : gm1 = conj((-1)^(2k+1)) * g1` is the twist at r = -1, (-1/varpi)_4 = (-1)^Q; `hbar : g1b = conj gm1` is the conjugation rule at nu = 1 (-conj 1 = -1). Correct.
- Algebra rechecked by hand: tau = -gmi, gν = -χb τ, gν - i g8 = 2 gν, gνb - i g8b = 0; and g1 = i(-1)^k τ, g1b = -conj g1. The conclusions follow as in the paper.

Joint satisfiability by the actual Gauss sums. I computed, at every prime p ≡ 5 mod 8 with p = 5 and 13 ≤ p < 1200 (51 primes), with chi from a primitive root (chi(2) = i), J = a + bi, k = (Q-1)/2, and the script's own `gt` and `symbol`: every equation `hdict`, `htw1`, `htw2`, `htw3`, `hbar`, `htw4` of `reduce_first` for b in {1, 3, -3, 5, 7, 9, 11}, and `hdict`, `htw`, `hbar` of `reduce_second`, to 1e-9, and chi(b)^4 = 1. All hold. So the hypotheses are jointly satisfiable by the real sums and the theorems are not vacuous. Note that the shipped script tests the hypotheses only through the conclusions (see Numerics).

## Comparator coverage

- Challenge.lean contains exactly ten theorems: trace_div, etilde_eq, dictionary, dictionary_pinned, Q_odd, chi_a_eq, chi_a_value, I_pow_Q, reduce_first, reduce_second. comparator.json `theorem_names` lists exactly these ten, with the `QuarticGauss.` prefix, and nothing else. `definition_names` is empty, correct since Challenge has no definitions (the Mathlib objects `gaussSum`, `MulChar`, `ZMod.stdAddChar` are not redefined).
- Solution.lean has the same ten names with types identical to Challenge (the diff shows only the added proof lines `apply foo'`). All ten depend only on `propext`, `Classical.choice`, `Quot.sound`, which equals `permitted_axioms`.
- `enable_nanoda: true` is in comparator.json although scripts/verify-comparator.sh says Palomar ignores it and registers nanoda and con-ron itself (the script strips it). Harmless; consider dropping it so the file contains only fields Palomar reads.
- Hypotheses of the Challenge statements use only Mathlib notions, so nothing in the statement surface depends on the development.

## README and yaml

- README, yaml and paper agree on the list of ten statements, the toolchain (v4.35.0), and the fact that there are no definitions and that class-sum hypotheses record the twist rule, symbol values and conjugation rule.
- Overstatement in the yaml scope line: "Formalized: ... Theorem B(1) ...". Only the ZMod half of B(1) (tau = i chi(a) · Σ chi(x) psi(2ax) and the unnormalized dictionary) is formalized; the g~(c) identification with Mathlib sums is not (R2). The yaml `fidelity.divergences` states the gap correctly; the scope line and the paper do not.
- The alignment entries "Proposition 5.1; Theorem A, first identity" and "Proposition 5.2; Theorem A, second identity" suggest Theorem A is partly formalized. Theorem A is not, per the yaml's own scope (R3).
- Alignment numbering is otherwise right (Lemma 3.1, Prop 3.2, Prop 4.2, Props 5.1 and 5.2; confirmed by compiling the paper). `Q_odd`'s source "Proposition 4.2: p = 5 mod 8 and Q odd" is right.
- README dictionary bullet writes "g₄(c) = conj(χ(2a)) τ(χ)" (unnormalized g₄ and τ), whereas the class-sum paragraph uses g̃ and τ = τ(χ)/√p. This is consistent only if g₄ = √p g̃; it is never said. Suggest defining g₄ or writing g̃₄(c) = conj(χ(2a)) τ(χ)/√p.
- yaml `status.axioms: []` and README "the axioms are propext, Quot.sound and Classical.choice" are compatible (empty means no non-standard axioms) but could be stated once the same way.
- yaml `review.status: self-assessed` and the AI-assistance statements are consistent with the paper. The yaml `automation.wall_time` ("about two hours") cannot be checked from the repository.
- The README `reduce_first` and `reduce_second` bullets are written with g̃ sums over c in {varpi, varpi-bar}; the Lean theorems only assert the algebra under hypotheses. The paragraph says "all as hypotheses", which is accurate, but a sentence "these are not statements about Gauss sums over Z[i]; no such object is defined in Lean" would prevent misreading.
- Paper abstract: "Everything except the reciprocity step is proved in Lean 4 with Mathlib" is false against the paper's own Section 7: also not formal are the facts about varpi (J = varpi, a ≡ 3 mod 4, b ≡ 6 mod 8, (2/varpi)_4), the twist and conjugation rules, the identification of the Gaussian-integer sums with the Mathlib sums, and the assembly of Theorem A (R1).
- Paper Section 1: "Theorem A is proved formally from Theorem B and from the twist rule and the conjugation rule" and Section 7 "Proved formally: ... Theorem B(1)" overstate in the same way (R1, R2). Section 7 correctly lists Theorem A as "proved, not formalized"; the Introduction and abstract contradict it.
- Section 6 says the statement file states "the ten theorems below"; the table lists all ten. Fine.
- Section 6 says nanoda and con-ron are used; the script confirms both come from the toolchain.

## Numerics

I read numerics/README.md against quarticgauss_check.py and the output file.

- Range and count: 13 ≤ p < 1200, p ≡ 5 mod 8, 50 primes. Correct (I recounted 50).
- Tolerances: 1e-9 for all complex identities (dictionary, pinned form, both class-sum identities) and 1e-12 for fourth-root-of-unity comparisons (chi(x) vs symbol, chi(a) vs -i^{(a^2-1)/4}, i^Q). Correct as stated.
- "Integer facts are exact; complex values are double precision": mostly accurate, but J is computed in floating point, rounded to integers, and only then are a^2+b^2 = p, a % 4, b % 8 asserted (with a 1e-9 check that J is within tolerance of the rounded value). So `a ≡ 3 mod 4`, `b ≡ 6 mod 8` are exact facts about the rounded value of a floating-point quantity. The residue symbol itself is exact (dictionary lookup of d^{(p-1)/4} mod p). Suggest saying "J is computed in floating point and rounded to Z[i]".
- "Checks the statements of Challenge.lean": it tests the pinned instances only. `dictionary` is tested only with the standard psi and the pinned chi at a = Re J, not for general chi, psi, a; `trace_div` and `etilde_eq` are not tested separately (README says so, accurately). `Q_odd`, `chi_a_eq`, `chi_a_value`, `I_pow_Q` are tested on the 50 values of (a, b) only. Suggest "checks the instances of the statements that occur at these primes".
- "the hypotheses of both statements are tested through their conclusions": accurate, but not individually. The twist rule at r = -i, b^3, 8, -1, the symbol values, the conjugation rule, and the pair (hdict, htw*) are never asserted separately. I did this check (see above; all pass), so I suggest adding those assertions to the script (about ten lines, using `gt` and `symbol` already there).
- The paper's Section 2 claim (2/varpi)_4 = i^{ab/2} is not tested by the script. I tested it separately: on all 294 primary primes a + bi (a odd, b even, a+b ≡ 1 mod 4, both signs of b and a, p ≡ 1 mod 4, p < 2000) the residue symbol (2/pi)_4 computed as 2^{(p-1)/4} mod pi equals i^{ab/2}. No exceptions.
- Paper Section 6/7 say numerics "confirm" `J = varpi`, the dictionary, chi(a), i^Q, and Theorem A for b in {1,3,5,7}, n in {-1,0,1,2}; this matches the script. It does not test negative b, b ≥ 9, or |n| > 2; the paper does not claim it does.
- p = 5 is excluded by the range (13 ≤ p) but the statements and hypotheses also hold at p = 5 (varpi = -1-2i; I verified).
- The script docstring refers to "Lemma reduce", which no longer matches the paper's Propositions 5.1 and 5.2.
- The output file is a single OK line, consistent with the script.

## Paper

Mathematics of the unformalized parts. I found no mathematical error. Details:

- Section 2.1 and 2.2. The residue symbol, supplementary law (i/pi)_4 = i^{(N pi - 1)/4}, and reciprocity for primary elements are stated correctly (primary = ≡ 1 mod (1+i)^3, i.e. b even and a+b ≡ 1 mod 4). The deduction that exactly one of pi, pi-bar induces chi is correct (the two induced characters are conjugate quartic characters, hence distinct). chi(-1) = chi(g)^{2Q} = (±i)^{2Q} = (-1)^Q = -1 is correct. The deduction a ≡ 3 mod 4: b ≡ 2 mod 4 from p ≡ 5 mod 8, then a + b ≡ 1 mod 4 gives a ≡ 3 mod 4. Correct. The class computation varpi ≡ 3 + 6i ≡ -1 + 2i = 1 + λ^3 (λ^3 = -2 + 2i) mod 4, and the same for varpi-bar, is correct.
- The law (2/pi)_4 = i^{ab/2} for primary pi = a + bi is correct as stated (numerical check above, 294 cases, no exception). The derivation i = chi(2) = i^{ab/2} gives ab/2 ≡ 1 mod 4, with a ≡ 3 mod 4 gives b/2 ≡ 3 mod 4, so b ≡ 6 mod 8. Correct. (p = 13: varpi = 3 - 2i, ab/2 = -3 ≡ 1.)
- The citation of IR Prop. 9.9.4 for J(chi, chi) = -chi(-1) varpi: I could not check the numbering offline. The statement is right (confirmed numerically at 51 primes: J is primary with (·/J) = chi). Please check the reference number against the book.
- Proposition 4.1 (chi(a) = -i^{(a^2-1)/4}). Correct. Checks: -a ≡ 1 mod 4 is primary and prime to varpi; (-1/varpi) = (-1)^Q = -1; the reciprocity sign (-1)^{((a^2-1)/4) Q} = 1 because (a^2-1)/4 is even for odd a (a^2 - 1 ≡ 0 mod 8); varpi ≡ bi mod a; (x/-q)_4 = x^{(q^2-1)/4} = (x^{q-1})^{(q+1)/4} ≡ 1 for inert -q; split pairs give conj pairs with product 1; (i/-a)_4 = i^{(a^2-1)/4}. Small gaps (not errors): (i) the paper should say that (N beta - 1)/4 mod 4 is additive over primary factors (N(b1 b2) - 1 = (N b1 - 1)(N b2 - 1) + (N b1 - 1) + (N b2 - 1)) so that the supplementary law multiplies; (ii) reciprocity is used with a composite primary modulus -a, which holds by multiplicativity and the fact that the sign exponent is additive mod 2; (iii) b prime to a (needed for "(b/-a)_4") is not stated, true since p is prime; (iv) the unit in -a = product of primary primes is 1, as the only unit ≡ 1 mod λ^3 is 1. Numerically confirmed for 50 primes.
- Section 2.3. Twist rule g~(r nu, c) = conj((r/c)) g~(nu, c): correct by d -> r^{-1} d; conjugation rule g~(nu, c-bar) = conj(g~(-nu-bar, c)): correct (I rederived it: conj g~(mu, c) = g~(-mu-bar, c-bar), then replace mu by -nu-bar). The paper's wording ("conjugating the definition gives ... e~(-nu-bar d-bar / c-bar)") writes the intermediate statement for the same nu and leaves the substitution implicit; fine.
- Section 3. Lemma 3.1 and Proposition 3.2 proofs are correct, as is the claim that 0..p-1 represent Z[i]/(c) (c divides no rational integer prime to p).
- Section 5 proofs of Props 5.1 and 5.2 are correct; rechecked each line. The assumption u ≠ 0 is unnecessary.
- Intro: "p ≥ 13" is unexplained; p = 5 is a valid case (varpi = -1 - 2i, a ≡ 3 mod 4, b ≡ 6 mod 8, both identities hold). Either allow p ≥ 5 or say that p = 5 is excluded only for convenience.
- Notation clash: b is the imaginary part of varpi = a + bi (b ≡ 6 mod 8) and also the odd integer in Theorem A, nu_b = -i b^3, chi(b). In Prop 4.1's proof, "b" is varpi's imaginary part and "(b/-a)_4" mixes with the chi(b) of Theorem A. Rename one (for example m for the odd integer).
- Intro claim "a finite combination of the values chi(q) ... is a finite combination of such class sums" is a heuristic consequence stated without proof; label it as a remark or drop "Since ...".
- Section 7 "Checked numerically: everything in Section 6, including Proposition 4.1" is accurate as to Prop 4.1; the Section 2 facts about varpi are only partly covered by the script (J = varpi and the congruences are; the (2/varpi) law and the twist and conjugation rules are not, except through the conclusions).
- Bibliography: the DDHL equation number (3.4) and the Zenodo DOIs could not be checked here.

## Summary of required and suggested changes

Required (fix before submission):

- R1. Abstract (last sentence) and Section 1 ("Theorem A is proved formally from Theorem B and from the twist rule..."): "Everything except the reciprocity step is proved in Lean" is false by the paper's own Section 7. Reword: what is formal is the ZMod-side dictionary, the arithmetic of Proposition 4.2, the trace lemma, and the two algebraic identities under the stated hypotheses; the residue-symbol facts about varpi, the twist and conjugation rules, the identification of the Gaussian-integer sums with the Mathlib sums, and the assembly of Theorem A are proved on paper only.
- R2. Section 7 ("Proved formally: ... Theorem B(1)"), yaml `status.scope`, and the sentence "Part (1) is proved formally ...": qualify Theorem B(1) as formalized only in its Z/pZ form (`dictionary`, `dictionary_pinned`), without the g~(c) side and without the sqrt p normalization.
- R3. yaml alignment sources "Proposition 5.1; Theorem A, first identity" and "Proposition 5.2; Theorem A, second identity": Theorem A is not formalized. Say "Proposition 5.1 (algebraic core of Theorem A, first identity)" and likewise for 5.2, or drop the Theorem A mention.

Suggested:

- S1. Drop the unneeded u ≠ 0 from Propositions 5.1 and 5.2, or note that Lean omits it.
- S2. Resolve the p ≥ 13 restriction (p = 5 works) and the clash between b in varpi = a + bi and b in Theorem A.
- S3. Check the Ireland-Rosen numbering "Prop. 9.9.4" and DDHL "(3.4)" against the sources.
- S4. Prop 4.1: add the one-line additivity of (N-1)/4 mod 4 over primary factors, mention reciprocity for composite moduli, and that b is prime to a.
- S5. numerics/README.md: say J is computed in floating point and rounded; say the checks cover the instances occurring at the 50 primes (not general chi, psi, a); and that the hypotheses of reduce_first/second are tested only through the conclusions. Better, add individual assertions of the hypotheses (they all pass at 51 primes including p = 5, b in {1,3,-3,5,7,9,11}), and the (2/varpi)_4 = i^{ab/2} check. Fix "Lemma reduce" in the script docstring.
- S6. README dictionary bullet: use g̃₄ and the 1/√p normalization, or define g₄; add a sentence that reduce_first/reduce_second contain no Gauss sums over Z[i].
- S7. comparator.json: consider removing `enable_nanoda` since Palomar ignores it.
- S8. State the axiom list identically in README and yaml (`axioms: []` meaning "no axioms beyond the three standard ones").
