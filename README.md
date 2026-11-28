# Disproof of Log-Concavity of Matroid $Z$-Polynomials at Rank 6 (705,931,771-Element Counterexample)

Unconditional Lean 4 (`v4.35.0` + Mathlib) formalization proving that there exists a finite, simple, connected rank-$6$ matroid (on $705{,}931{,}771$ elements, via hyperplane-coalescence over $\mathbb{F}_q$) whose $Z$-polynomial $Z_M(t)$ fails log-concavity ($z_2(M)^2 < z_1(M) z_3(M)$). Companion to [`matroid-zm-rank6-m163-lean`](https://github.com/Jac0xb/matroid-zm-rank6-m163-lean) and the rank $\le 5$ real-rootedness repos.

## Exported Theorems (`Challenge.lean`)

- `ZmRank6.zPoly_u23_calibration`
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
- G. Bérczi, B. Coron, C. Eur, and S. Li, *Chow polynomials and chain polynomials of matroids are not log-concave*, [arXiv:2610.17135](https://arxiv.org/abs/2610.17135) (2026).

## Acknowledgments & License

Developed by Jacob (`@Jac0xb`) with AI assistance under human review and formal verification. Released under the [Apache-2.0 License](LICENSE).
