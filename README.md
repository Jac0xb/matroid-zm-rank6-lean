# Disproof of Log-Concavity of Matroid $Z$-Polynomials at Rank 6

Unconditional Lean 4 (`v4.35.0` + Mathlib) formalization proving that there exist finite, simple, connected rank-$6$ matroids — at arbitrarily large ground-set cardinalities — whose $Z$-polynomial $Z_M(t)$ has strictly positive coefficients $z_0, \dots, z_6$ violating log-concavity ($z_2(M)^2 < z_1(M) z_3(M)$), sharpening Mingfei Guo's rank-$7$ counterexample built from the framework of Bérczi, Coron, Eur, and Li ([arXiv:2610.17135](https://arxiv.org/abs/2610.17135)). Companion to [`matroid-zm-rank6-m163-lean`](https://github.com/Jac0xb/matroid-zm-rank6-m163-lean) (smaller $705{,}931{,}771$-element witness) and the rank $\le 5$ real-rootedness repos.

The two compared theorems in `Challenge.lean` establish pure existence (`exists_simple_connected_rank6_zPoly_not_logConcave`) and unbounded-cardinality existence (`∀ N, ∃ M` with `N ≤ Fintype.card α`, `infinitely_many_simple_connected_rank6_zPoly_not_logConcave`). Internally in `Solution` modules, these existentials are witnessed using truncated direct sums $T(G_{4,6,181} \oplus U_{3,n})$ over $\mathbb{F}_{181}$; that specific named construction is internal to `Solution` rather than part of the compared `Challenge.lean` statements.

*Priority and ancillary checks:* Novelty is stated relative to the cited papers; broader priority across the wider literature is left open. An elementary $U_{2,3}$ calibration check (`ZmRank6.zPoly_u23_calibration`) is retained as an ancillary check in `Solution` modules rather than a selected theorem in `comparator.json`.

## Exported Theorems (`Challenge.lean`)

- `ZmRank6.exists_simple_connected_rank6_zPoly_not_logConcave`
- `ZmRank6.infinitely_many_simple_connected_rank6_zPoly_not_logConcave`

## Verification Summary

- **Toolchain:** Lean `v4.35.0` + Mathlib (exact pins in `lean-toolchain` and `lake-manifest.json`).
- **Local pre-submission checks:** Built locally with `lake build` and checked locally with `lake comparator --config comparator.json --paranoid` prior to submission. Authoritative server-side build, warning, and kernel verification outputs for this commit are recorded in Palomar's mechanical verification report.
- **Axiom Hygiene:** No `sorry`, `native_decide`, or custom axioms in `Solution` modules; `comparator.json` restricts all compared theorems strictly to the standard Lean axioms `[propext, Quot.sound, Classical.choice]`.

## Reproduce Locally

```bash
lake build
lake comparator --config comparator.json --paranoid
```

*(On macOS, pass `--inadvisably-no-sandbox` to `lake comparator` if bubblewrap is unavailable; on Linux, the default sandboxed comparator runs directly.)*

## References

- N. Proudfoot, Y. Xu, and B. Young, *The Z-polynomial of a matroid*, Electron. J. Combin. **25**(1) (2018), #P1.26, [arXiv:1706.05575](https://arxiv.org/abs/1706.05575).
- B. Elias, N. Proudfoot, and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*, Adv. Math. **299** (2016), 36–70, [arXiv:1412.7408](https://arxiv.org/abs/1412.7408).
- J. N. Eberhardt, *Condensed configurations and valuative matroid invariants*, [arXiv:2609.20903](https://arxiv.org/abs/2609.20903) (2026).
- G. Bérczi, B. Coron, C. Eur, and S. Li, *Chow polynomials and chain polynomials of matroids are not log-concave*, [arXiv:2610.17135](https://arxiv.org/abs/2610.17135) (2026).

## Acknowledgments & License

Developed by Jacob (`@Jac0xb`) with AI assistance under human review and formal verification. Released under the [Apache-2.0 License](LICENSE).
