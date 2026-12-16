# AMI-006 | An asymmetric entropic sum-product inequality via crossed anchors

**Research report · v1.0 (2026)**

[English report (PDF)](paper/AMI-006-Entropic-Sum-Product.pdf) · [LaTeX](paper/main.tex) · [中文说明](docs/中文说明.md)

## Abstract

This report gives a weighted Shannon-entropy inequality for the sum and product of two independent discrete real random variables, without requiring identical laws. The proof lifts two posterior samples on a common product fibre to a collinear triple. Matching each translation coordinate to the opposite input law bounds the set of slopes, allowing a cubic incidence estimate on probability layers. Countable support and an atom at zero are permitted.

**Keywords:** sum-product phenomenon; Shannon entropy; additive combinatorics; incidence geometry; Szemeredi-Trotter theorem.

## Main theorem and comparison

For independent discrete real random variables X and Y of finite Shannon entropy, let t = H(X) + H(Y). The report proves 8 H(X+Y) + 3 H(XY) ≥ 7t − C log₂(2+t) for an absolute constant C. For independent copies of one law of entropy h, the leading asymptotic coefficient for the larger output entropy is 14/11, compared with 8/7 in [Li's Theorem 1.5 and Corollary 7.6](https://arxiv.org/html/2607.29042v1). This is not a pointwise comparison at finite h, a finite-set record, or a proof of Li's conjecture.

Attention Mathematics Research Institute (AMI) is an independent research project, not a claimed academic affiliation. Zhang Xun initiated and maintains the project; he is not listed as a mathematical author. No human or AI is listed in an author byline for this report. The proof and internal reviews were AI-led. This report has not had external human peer review, and Lean verifies only specified geometric and counting statements, not the main theorem. The related-work search is targeted, not exhaustive; no priority or world-record claim is made.

- [AI contributions and human role](AI-DISCLOSURE.md)
- [Reproduction guide](VERIFICATION.md) and [SHA-256 manifest](SHA256SUMS)
- [Citation](CITATION.bib) and [comparison with prior work](docs/RELATED-WORK.md)
- [Licensing and third-party materials](LICENSING.md)

Suggested citation: *An asymmetric entropic sum-product inequality via crossed anchors*. AMI-006 Research Report, v1.0 (2026), issued by Attention Mathematics Research Institute (independent research project).

## Mathematical feedback

Mathematical review, counterexamples, and references to relevant prior or subsequent work are welcome through this repository's Issues. When possible, include a theorem or page reference, a reproducible example, or a bibliographic citation.
