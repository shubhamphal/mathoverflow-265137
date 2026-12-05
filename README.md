# Non-Normality of the Nielsen IA-Automorphisms of a Profinite Free Group of Rank 2

[![CI](https://github.com/shubhamphal/mathoverflow-265137/actions/workflows/ci.yml/badge.svg)](https://github.com/shubhamphal/mathoverflow-265137/actions/workflows/ci.yml)
[![Palomar Preflight](https://github.com/shubhamphal/mathoverflow-265137/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/shubhamphal/mathoverflow-265137/actions/workflows/palomar-preflight.yml)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

This repository contains a complete, self-contained Lean 4 formalization and companion AMS LaTeX
paper ([`paper/mathoverflow_265137.tex`](paper/mathoverflow_265137.tex),
[`paper/mathoverflow_265137.pdf`](paper/mathoverflow_265137.pdf)) resolving in the negative
[MathOverflow question 265137](https://mathoverflow.net/questions/265137) (*"Do the \"Nielsen\"
IA-automorphisms of a profinite free group $\widehat{F}$ of rank 2 form a normal subgroup of
$\mathrm{Aut}(\widehat{F})$?"*, posed by Will Chen on March 20, 2017).

## Mathematical Summary

Let $F$ be the discrete free group of rank $2$ with profinite completion $\eta : F \hookrightarrow
\widehat{F}$, equip $\mathrm{Aut}(\widehat{F})$ with the profinite congruence topology, let
$\mathcal{N} = \overline{\mathrm{Aut}(F)} = \mathrm{im}(\widehat{\mathrm{Aut}(F)} \to
\mathrm{Aut}(\widehat{F}))$ be the closed subgroup of profinite Nielsen automorphisms, and let
$\mathrm{IAut}(\widehat{F}) = \ker(\mathrm{Aut}(\widehat{F}) \to
\mathrm{Aut}(\widehat{\mathbb{Z}}^2))$. Studying the left monodromy action
$\rho : \mathrm{Aut}(\widehat{F}) \to \mathrm{Sym}(\mathcal{C}) \cong S_{19}$ on the
$19 = 9 + 10$ open normal $A_5$-covers of $\widehat{F}$ partitioned into $\mathcal{C}_3 \sqcup
\mathcal{C}_5$ by the order ($3$ or $5$) of the image of $[x_0, x_1]$, we prove:

1. **Negative resolution (Theorem 1.1):** $\mathcal{K} = \mathrm{IAut}(\widehat{F}) \cap
   \mathcal{N}$ is **not** normal in $\mathrm{Aut}(\widehat{F})$: for every
   $u \in \widehat{\mathbb{Z}}^\times$ with $u \equiv 2, 3 \pmod{5}$, the single-basis scaling
   $\sigma_u : (x_0, x_1) \mapsto (x_0^u, x_1)$ conjugates an element $\varphi \in \mathcal{K}$
   into $\mathrm{IAut}(\widehat{F}) \setminus \mathcal{N}$.
2. **Exact $A_5$-cover monodromy, mod-$5$ dichotomy, and non-subnormality (Theorem 1.2):** Via a
   self-contained $\mathrm{SL}_2(\mathbb{Z}/M\mathbb{Z})$ $2$-rank obstruction, Goursat's
   lemma, profinite compactness, and mod-$4$ abelianization parity characters,
   $\rho(\mathcal{N}) \cong S_9 \times S_{10}$, $\rho(\mathcal{K}) \cong A_9 \times A_{10}$
   ($[\mathcal{K} : \mathrm{Inn}(\widehat{F})] \ge 329204736000$),
   $\rho(\mathrm{Aut}(\widehat{F})) \cong S_{19}$, and
   $\rho(\langle\langle\mathcal{K}\rangle\rangle_{\mathrm{IAut}(\widehat{F})}) =
   \rho(\langle\langle\mathcal{K}\rangle\rangle_{\mathrm{Aut}(\widehat{F})}) \cong A_{19}$;
   $\rho(\sigma_u)$ normalizes $\rho(\mathcal{K})$ iff $u \equiv \pm 1 \pmod{5}$ and lies in
   $\rho(\mathcal{K})$ iff $u \equiv 1, 19 \pmod{30}$; none of the six inner/outer inclusions of
   $\mathcal{K}$ and $\mathcal{N}$ is normal or subnormal of any defect $d \ge 0$, with
   normalizer indices $\ge \binom{19}{9} = 92378$ and normal-closure indices
   $\ge 2\binom{19}{9} = 184756$.
3. **Puncture-preserving contrast (Theorem 1.3):** Every puncture-preserving automorphism of
   $\widehat{F}$ stabilizes $\mathcal{C}_3$ and $\mathcal{C}_5$ and normalizes
   $\rho(\mathcal{K})$.

## Exported Theorems

All proofs live in [`Mathoverflow265137.lean`](Mathoverflow265137.lean) (`8,617` lines, `7` Mathlib
imports, `35` public definitions and `2` instances starting at
[`Mathoverflow265137.lean#L61`](Mathoverflow265137.lean#L61), `22` exported theorems, zero `sorry`,
zero `decide` or `native_decide`, depending strictly on `propext`, `Classical.choice`, and
`Quot.sound`):

| Theorem | Source line | Role |
| :--- | :--- | :--- |
| `Mathoverflow265137.freeGrp2Eta_injective` | [`Mathoverflow265137.lean#L598`](Mathoverflow265137.lean#L598) | Proposition 2.1: injectivity of $\eta : F \hookrightarrow \widehat{F}$ |
| `Mathoverflow265137.isTopologicalGroup_aut` | [`Mathoverflow265137.lean#L643`](Mathoverflow265137.lean#L643) | Proposition 2.2(1): topological group structure on $\mathrm{Aut}(P)$ |
| `Mathoverflow265137.t2_and_totallyDisconnected_aut` | [`Mathoverflow265137.lean#L694`](Mathoverflow265137.lean#L694) | Proposition 2.2(1): Hausdorff and totally disconnected $\mathrm{Aut}(P)$ |
| `Mathoverflow265137.mem_nielsenSubgroup_iff` | [`Mathoverflow265137.lean#L751`](Mathoverflow265137.lean#L751) | Proposition 2.2(2): closure and quotient characterization of $\mathcal{N}$ |
| `Mathoverflow265137.compactSpace_aut_and_existsUnique_asadaHom` | [`Mathoverflow265137.lean#L1154`](Mathoverflow265137.lean#L1154) | Proposition 2.3: compactness of $\mathrm{Aut}(\widehat{F})$ and Asada extension |
| `Mathoverflow265137.iautSubgroup_normal` | [`Mathoverflow265137.lean#L1344`](Mathoverflow265137.lean#L1344) | Proposition 2.4: normality of $\mathrm{IAut}(\widehat{F})$ in $\mathrm{Aut}(\widehat{F})$ |
| `Mathoverflow265137.iautSubgroup_characterizations` | [`Mathoverflow265137.lean#L1474`](Mathoverflow265137.lean#L1474) | Proposition 2.4(1)--(2): abelianization and commutator characterizations of $\mathrm{IAut}(\widehat{F})$ |
| `Mathoverflow265137.innSubgroup_le_nielsenIAutSubgroup` | [`Mathoverflow265137.lean#L1563`](Mathoverflow265137.lean#L1563) | Proposition 2.5: inclusion $\mathrm{Inn}(\widehat{F}) \le \mathcal{K}$ |
| `Mathoverflow265137.existsUnique_basisScalingAut` | [`Mathoverflow265137.lean#L1838`](Mathoverflow265137.lean#L1838) | Proposition 2.6: single-basis scaling automorphisms $\sigma_u \in \mathrm{Aut}(\widehat{F})$ |
| `Mathoverflow265137.mulAut_alt5_equiv_perm5` | [`Mathoverflow265137.lean#L4242`](Mathoverflow265137.lean#L4242) | Proposition 4.1: group isomorphism $\mathrm{Aut}(A_5) \cong S_5$ |
| `Mathoverflow265137.card_a5_generating_pairs` | [`Mathoverflow265137.lean#L4246`](Mathoverflow265137.lean#L4246) | Proposition 4.2: exact count $|\mathrm{Gen}(A_5)| = 2280$ |
| `Mathoverflow265137.exists_a5CoverEquiv` | [`Mathoverflow265137.lean#L4412`](Mathoverflow265137.lean#L4412) | Proposition 4.3: bijection $\mathrm{Fin}\,19 \simeq \mathcal{C}$ |
| `Mathoverflow265137.card_and_higman_partition_a5Cover` | [`Mathoverflow265137.lean#L4430`](Mathoverflow265137.lean#L4430) | Theorem 1.2(1): $|\mathcal{C}| = 19$ and Higman $9 + 10$ partition |
| `Mathoverflow265137.isOpen_ker_and_inn_le_ker_coverMonodromy` | [`Mathoverflow265137.lean#L4476`](Mathoverflow265137.lean#L4476) | Theorem 1.2(1): openness of $\ker(\rho)$ and $\mathrm{Inn}(\widehat{F}) \le \ker(\rho)$ |
| `Mathoverflow265137.blockStabilizer_and_evenBlockSubgroup_structure` | [`Mathoverflow265137.lean#L5581`](Mathoverflow265137.lean#L5581) | Theorem 1.2(2): $\mathcal{B} \cong S_9 \times S_{10}$, $\mathcal{E} \cong A_9 \times A_{10}$, $|\mathcal{E}| = 329204736000$ |
| `Mathoverflow265137.nielsenSubgroup_monodromy` | [`Mathoverflow265137.lean#L5670`](Mathoverflow265137.lean#L5670) | Theorem 1.2(3): exact Nielsen monodromy $\rho(\mathcal{N}) = S_9 \times S_{10}$ |
| `Mathoverflow265137.nielsenIAutSubgroup_monodromy_and_inn_index` | [`Mathoverflow265137.lean#L7277`](Mathoverflow265137.lean#L7277) | Theorem 1.2(3): $\rho(\mathcal{K}) = A_9 \times A_{10}$ and $[\mathcal{K} : \mathrm{Inn}(\widehat{F})] \ge 329204736000$ |
| `Mathoverflow265137.exists_profiniteUnit_mod_five` | [`Mathoverflow265137.lean#L7909`](Mathoverflow265137.lean#L7909) | Theorem 1.2(4): lifting $(\mathbb{Z}/5\mathbb{Z})^\times$ to $\widehat{\mathbb{Z}}^\times$ |
| `Mathoverflow265137.basisScaling_mod_five_dichotomy` | [`Mathoverflow265137.lean#L7929`](Mathoverflow265137.lean#L7929) | Theorem 1.2(4): sharp mod-$5$ and mod-$30$ dichotomy for $\sigma_u$ |
| `Mathoverflow265137.mathoverflow_265137` | [`Mathoverflow265137.lean#L7997`](Mathoverflow265137.lean#L7997) | Theorem 1.1: non-normality of $\mathcal{K} = \mathrm{IAut}(\widehat{F}) \cap \mathcal{N}$ in $\mathrm{Aut}(\widehat{F})$ |
| `Mathoverflow265137.full_monodromy_non_subnormality_and_index_bounds` | [`Mathoverflow265137.lean#L8203`](Mathoverflow265137.lean#L8203) | Theorem 1.2(5)--(6): $\rho(\mathrm{Aut}(\widehat{F})) = S_{19}$, $\rho(\langle\langle\mathcal{K}\rangle\rangle) = A_{19}$, non-subnormality, indices $92378$ and $184756$ |
| `Mathoverflow265137.puncturePreserving_monodromy_contrast` | [`Mathoverflow265137.lean#L8516`](Mathoverflow265137.lean#L8516) | Theorem 1.3: puncture-preserving monodromy normalization contrast |

## Building and Independent Verification

The toolchain is pinned to `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2` (see
[`lean-toolchain`](lean-toolchain) and [`lakefile.toml`](lakefile.toml)).

```bash
lake exe cache get
lake build
./scripts/check-lean-sources.py
./scripts/verify-comparator.sh
bundle exec ruby scripts/validate-formalization.rb formalization.yaml
bundle exec ruby test/validate_formalization_test.rb
```

Independent statement-and-axiom verification is configured in [`comparator.json`](comparator.json)
comparing [`Challenge.lean`](Challenge.lean) against [`Solution.lean`](Solution.lean) with
[`leanprover/comparator`](https://github.com/leanprover/comparator) and Nanoda kernel checking
enabled. Metadata follows [`formalization.yaml`](formalization.yaml) (`v0.4`) for submission via
the [Palomar Registry](https://submit.palomar-registry.org/).

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the Apache License
2.0 ([`LICENSE`](LICENSE)).
