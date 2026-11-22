module

public import DartLean.Slop.Regular.CleanMatrix
public import DartLean.Slop.RingProperties.P_53.Def


/-!
# Weakly clean rings glue across complementary Peirce corners, and pass to matrix rings

This file proves J. Šter, *Corner rings of a clean ring need not be clean*, Comm. Algebra **40**
(2012), 1595–1604, **Proposition 3.3(i)**:

> If `e` is an idempotent of `S` such that `eSe` and `(1-e)S(1-e)` are weakly clean rings, then `S`
> is weakly clean. In particular, if `R` is weakly clean then `Mₙ(R)` is weakly clean for every `n`.

(The *converse* direction, "a corner of a weakly clean ring is weakly clean" — Šter's Proposition
3.3(ii) — is `MP_7_P_53` in `DartLean/Slop/RingProperties/P_53/Meta.lean`.)

Together with `DartLean/Slop/Matrix/Morita.lean`'s `MP_1_of_MP_2_and_MP_8` this also gives Morita
invariance of weak cleanness, exactly as Šter remarks.

## The argument (Šter's own computation, transcribed flat)

Šter writes the Peirce decomposition of `S` at `e` as a `2 × 2` block ring
`S = [[eSe, eSf], [fSe, fSf]]` with `f = 1 - e`, and manipulates block matrices. No block-matrix
ring isomorphism is needed to formalize this: a block matrix `[[α, β], [γ, δ]]` *is* the ring
element `α + β + γ + δ`, and block multiplication *is* multiplication in `S`, because the Peirce
orthogonality relations (`eSf · eSe = 0`, etc.) make all the cross terms vanish. So the whole
proof is carried out flatly, with the block bookkeeping replaced by explicit absorption hypotheses
(`e * α = α`, `α * e = α`, …) — the same style as `isClean_of_corner_isClean`.

Write `A = a + b + c + d` for the Peirce decomposition of `A : S` (`a = eAe`, `b = eAf`, `c = fAe`,
`d = fAf`). Weak cleanness of `a` in `eSe` gives `a - g - u = (e - g) x a` with `g` idempotent,
`u` a unit of `eSe` with inverse `u'`, and `x ∈ eSe`. Put

```
p = e - x + g x ∈ eSe,   w = p b ∈ eSf,   d' = d - c u' w ∈ fSf,
```

and apply weak cleanness of `d'` in `fSf`: `d' - k - v = (f - k) y d'`. Rearranging (using
`f y = y`, `f d' = d'`) gives `q d' = k + v` for `q = f - y + k y ∈ fSf`, i.e. the identity

```
q c u' w = q d - k - v.                                             (★)
```

Šter's witnesses are then `E = [[g, 0], [0, k]] = g + k`, `X = [[x, 0], [0, y]] = x + y` and

```
      ⎡ e        0 ⎤   ⎡ u   w ⎤   ⎡    u        w      ⎤
U  =  ⎢            ⎥ · ⎢       ⎥ = ⎢                    ⎥ = u + w + q c + q d - k,
      ⎣ q c u'   f ⎦   ⎣ 0   v ⎦   ⎣  q c    q d - k    ⎦
```

the last equality being (★). The first factor is `1 + z` with `z = q c u' ∈ fSe` square-zero, the
second is `u + w + v`, a unit with explicit inverse `u' - u' w v' + v'`; so `U` is a unit. Finally

```
A - E - U = (a - g - u) + (b - w) + (c - q c) + (d - q d)
          = (x - gx) a + (x - gx) b + (y - ky) c + (y - ky) d
          = (1 - E) X A,
```

using `(1 - E) X = (x - gx) + (y - ky)` and the vanishing of the four "wrong-block" products
`(x - gx) c`, `(x - gx) d`, `(y - ky) a`, `(y - ky) b`.

The matrix corollary is induction on `n` reusing the block-corner infrastructure of
`DartLean/Slop/Regular/CleanMatrix.lean` (`E0_idem`, `cornerEquivLeft`, `cornerEquivRight`,
`matrixFin1Equiv`): inside `Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R`, the corners of the
block-diagonal idempotent `diag(1, 0)` are `Mₙ(R)` and `M₁(R) ≅ R`.
-/

@[expose] public section

namespace DartLean

universe u

open Corner

namespace P53

/-- **Weak cleanness glues across a pair of complementary Peirce corners.**

J. Šter, *Corner rings of a clean ring need not be clean*, Comm. Algebra **40** (2012), 1595–1604,
Proposition 3.3(i): if `e` is an idempotent of `S` and both `eSe` and `(1-e)S(1-e)` are weakly
clean, then `S` is weakly clean. See the module docstring for the (verbatim) construction of the
idempotent `E`, the unit `U` and the coefficient `X`. -/
theorem weaklyClean_of_corner {S : Type u} [Ring S] {e : S} (he : IsIdempotentElem e)
    (h1 : P_53 he.Corner) (h2 : P_53 he.one_sub.Corner) : P_53 S := by
  have hef0 : e * (1 - e) = 0 := he.mul_one_sub_self
  have hfe0 : (1 - e) * e = 0 := he.one_sub_mul_self
  have hfe : IsIdempotentElem (1 - e) := he.one_sub
  -- Peirce orthogonality: an element of `Se` times an element of `(1-e)S` vanishes, and dually.
  have hkill : ∀ α β : S, α * e = α → (1 - e) * β = β → α * β = 0 := by
    intro α β hα hβ
    calc α * β = α * e * ((1 - e) * β) := by rw [hα, hβ]
      _ = α * (e * (1 - e)) * β := by noncomm_ring
      _ = 0 := by rw [hef0]; noncomm_ring
  have hkill' : ∀ α β : S, α * (1 - e) = α → e * β = β → α * β = 0 := by
    intro α β hα hβ
    calc α * β = α * (1 - e) * (e * β) := by rw [hα, hβ]
      _ = α * ((1 - e) * e) * β := by noncomm_ring
      _ = 0 := by rw [hfe0]; noncomm_ring
  -- **A generic corner-decomposition extractor** (used for both `e` and `1 - e`), turning weak
  -- cleanness inside the corner ring into flat data in `S`.
  have extract : ∀ {ν : S} (hν : IsIdempotentElem ν), P_53 hν.Corner → ∀ {t : S},
      ν * t = t → t * ν = t →
      ∃ ε μ μ' ρ : S, ε * ε = ε ∧ ν * ε = ε ∧ ε * ν = ε ∧
        ν * μ = μ ∧ μ * ν = μ ∧ ν * μ' = μ' ∧ μ' * ν = μ' ∧ ν * ρ = ρ ∧ ρ * ν = ρ ∧
        μ * μ' = ν ∧ μ' * μ = ν ∧ t - ε - μ = (ν - ε) * ρ * t := by
    intro ν hν hcl t hνt htν
    obtain ⟨ε, μ, ρ, hεidem, hμ, hteq⟩ :=
      hcl ⟨t, (Subsemigroup.mem_corner_iff hν).mpr ⟨hνt, htν⟩⟩
    obtain ⟨U, hU⟩ := hμ
    have h1ν : (1 : hν.Corner).val = ν := rfl
    refine ⟨ε.val, μ.val, ((U⁻¹ : hν.Cornerˣ) : hν.Corner).val, ρ.val,
      congrArg Subtype.val hεidem, mul_val hν ε, val_mul hν ε, mul_val hν μ, val_mul hν μ,
      mul_val hν _, val_mul hν _, mul_val hν ρ, val_mul hν ρ, ?_, ?_, ?_⟩
    · have h := congrArg Subtype.val U.mul_inv
      rwa [hU, h1ν] at h
    · have h := congrArg Subtype.val U.inv_mul
      rwa [hU, h1ν] at h
    · exact congrArg Subtype.val hteq
  intro A
  -- ## Peirce components of `A`
  set a : S := e * A * e with ha
  set b : S := e * A * (1 - e) with hb
  set c : S := (1 - e) * A * e with hc
  set d : S := (1 - e) * A * (1 - e) with hd
  have hsum : a + b + c + d = A := by rw [ha, hb, hc, hd]; noncomm_ring
  have hea : e * a = a := by
    have h : e * a = e * e * A * e := by rw [ha]; noncomm_ring
    rw [h, he.eq]
  have hae : a * e = a := by
    have h : a * e = e * A * (e * e) := by rw [ha]; noncomm_ring
    rw [h, he.eq]
  have heb : e * b = b := by
    have h : e * b = e * e * A * (1 - e) := by rw [hb]; noncomm_ring
    rw [h, he.eq]
  have hbf : b * (1 - e) = b := by
    have h : b * (1 - e) = e * A * ((1 - e) * (1 - e)) := by rw [hb]; noncomm_ring
    rw [h, hfe.eq]
  have hfc : (1 - e) * c = c := by
    have h : (1 - e) * c = (1 - e) * (1 - e) * A * e := by rw [hc]; noncomm_ring
    rw [h, hfe.eq]
  have hce : c * e = c := by
    have h : c * e = (1 - e) * A * (e * e) := by rw [hc]; noncomm_ring
    rw [h, he.eq]
  have hfd : (1 - e) * d = d := by
    have h : (1 - e) * d = (1 - e) * (1 - e) * A * (1 - e) := by rw [hd]; noncomm_ring
    rw [h, hfe.eq]
  have hdf : d * (1 - e) = d := by
    have h : d * (1 - e) = (1 - e) * A * ((1 - e) * (1 - e)) := by rw [hd]; noncomm_ring
    rw [h, hfe.eq]
  -- ## Weak cleanness of `a` in `eSe`
  obtain ⟨g, u, u', x, hgg, hgl, hgr, hul, hur, hu'l, hu'r, hxl, hxr, huu', hu'u, haeq⟩ :=
    extract he h1 hea hae
  -- `p = e - x + g x ∈ eSe`, `w = p b ∈ eSf`
  obtain ⟨p, hp⟩ : ∃ p : S, p = e - x + g * x := ⟨_, rfl⟩
  have hep : e * p = p := by
    calc e * p = e * e - e * x + e * g * x := by rw [hp]; noncomm_ring
      _ = e - x + g * x := by rw [he.eq, hxl, hgl]
      _ = p := hp.symm
  obtain ⟨w, hw⟩ : ∃ w : S, w = p * b := ⟨_, rfl⟩
  have hew : e * w = w := by
    calc e * w = e * p * b := by rw [hw]; noncomm_ring
      _ = p * b := by rw [hep]
      _ = w := hw.symm
  have hwf : w * (1 - e) = w := by
    calc w * (1 - e) = p * (b * (1 - e)) := by rw [hw]; noncomm_ring
      _ = p * b := by rw [hbf]
      _ = w := hw.symm
  -- `d' = d - c u' w ∈ fSf`
  obtain ⟨d', hd'⟩ : ∃ d' : S, d' = d - c * u' * w := ⟨_, rfl⟩
  have hfd' : (1 - e) * d' = d' := by
    calc (1 - e) * d' = (1 - e) * d - (1 - e) * c * u' * w := by rw [hd']; noncomm_ring
      _ = d - c * u' * w := by rw [hfd, hfc]
      _ = d' := hd'.symm
  have hd'f : d' * (1 - e) = d' := by
    calc d' * (1 - e) = d * (1 - e) - c * u' * (w * (1 - e)) := by rw [hd']; noncomm_ring
      _ = d - c * u' * w := by rw [hdf, hwf]
      _ = d' := hd'.symm
  -- ## Weak cleanness of `d'` in `fSf`
  obtain ⟨k, v, v', y, hkk, hkl, hkr, hvl, hvr, hv'l, hv'r, hyl, hyr, hvv', hv'v, hdeq⟩ :=
    extract hfe h2 hfd' hd'f
  obtain ⟨q, hq⟩ : ∃ q : S, q = (1 - e) - y + k * y := ⟨_, rfl⟩
  have hfq : (1 - e) * q = q := by
    calc (1 - e) * q = (1 - e) * (1 - e) - (1 - e) * y + (1 - e) * k * y := by rw [hq]; noncomm_ring
      _ = (1 - e) - y + k * y := by rw [hfe.eq, hyl, hkl]
      _ = q := hq.symm
  have hqf : q * (1 - e) = q := by
    calc q * (1 - e) = (1 - e) * (1 - e) - y * (1 - e) + k * (y * (1 - e)) := by
          rw [hq]; noncomm_ring
      _ = (1 - e) - y + k * y := by rw [hfe.eq, hyr]
      _ = q := hq.symm
  -- Rearranged form of the second weak-clean equation: `q d' = k + v`.
  have hstep : ((1 - e) - k) * y = y - k * y := by
    calc ((1 - e) - k) * y = (1 - e) * y - k * y := by noncomm_ring
      _ = y - k * y := by rw [hyl]
  have hqd' : q * d' = k + v := by
    have h1 : q * d' = (1 - e) * d' - (y - k * y) * d' := by rw [hq]; noncomm_ring
    rw [h1, hfd', ← hstep, ← hdeq]
    abel
  -- (★) `q c u' w = q d - k - v`
  have hkey : q * (c * u' * w) = q * d - k - v := by
    have h1 : q * d - q * (c * u' * w) = k + v := by
      rw [← hqd', hd']; noncomm_ring
    have h2 : q * (c * u' * w) = q * d - (k + v) := by rw [← h1]; abel
    rw [h2]; abel
  -- ## The square-zero element `z = q c u' ∈ fSe`
  obtain ⟨z, hz⟩ : ∃ z : S, z = q * c * u' := ⟨_, rfl⟩
  have hu'q : u' * q = 0 := hkill u' q hu'r hfq
  have hu'v : u' * v = 0 := hkill u' v hu'r hvl
  have hzz : z * z = 0 := by
    calc z * z = q * c * (u' * q) * c * u' := by rw [hz]; noncomm_ring
      _ = 0 := by rw [hu'q]; noncomm_ring
  have hzu : z * u = q * c := by
    calc z * u = q * c * (u' * u) := by rw [hz]; noncomm_ring
      _ = q * (c * e) := by rw [hu'u]; noncomm_ring
      _ = q * c := by rw [hce]
  have hzw : z * w = q * d - k - v := by
    calc z * w = q * (c * u' * w) := by rw [hz]; noncomm_ring
      _ = q * d - k - v := hkey
  have hzv : z * v = 0 := by
    calc z * v = q * c * (u' * v) := by rw [hz]; noncomm_ring
      _ = 0 := by rw [hu'v]; noncomm_ring
  -- ## `U = (1 + z) (u + w + v)` is a unit
  have hwu' : w * u' = 0 := hkill' w u' hwf hu'l
  have huv' : u * v' = 0 := hkill u v' hur hv'l
  have hvu' : v * u' = 0 := hkill' v u' hvr hu'l
  have hv'w : v' * w = 0 := hkill' v' w hv'r hew
  have hv'u : v' * u = 0 := hkill' v' u hv'r hul
  have hMinv1 : (u + w + v) * (u' - u' * w * v' + v') = 1 := by
    calc (u + w + v) * (u' - u' * w * v' + v')
        = u * u' - u * u' * w * v' + u * v' + w * u' - w * u' * (w * v') + w * v'
          + v * u' - v * u' * (w * v') + v * v' := by noncomm_ring
      _ = e - e * w * v' + 0 + 0 - 0 * (w * v') + w * v' + 0 - 0 * (w * v') + (1 - e) := by
          rw [huu', huv', hwu', hvu', hvv']
      _ = e - w * v' + w * v' + (1 - e) := by rw [hew]; noncomm_ring
      _ = 1 := by abel
  have hMinv2 : (u' - u' * w * v' + v') * (u + w + v) = 1 := by
    calc (u' - u' * w * v' + v') * (u + w + v)
        = u' * u + u' * w + u' * v - u' * w * (v' * u) - u' * w * (v' * w) - u' * w * (v' * v)
          + v' * u + v' * w + v' * v := by noncomm_ring
      _ = e + u' * w + 0 - u' * w * 0 - u' * w * 0 - u' * w * (1 - e) + 0 + 0 + (1 - e) := by
          rw [hu'u, hu'v, hv'u, hv'w, hv'v]
      _ = e + u' * w - u' * (w * (1 - e)) + (1 - e) := by noncomm_ring
      _ = e + u' * w - u' * w + (1 - e) := by rw [hwf]
      _ = 1 := by abel
  have hMunit : IsUnit (u + w + v) :=
    ⟨⟨u + w + v, u' - u' * w * v' + v', hMinv1, hMinv2⟩, rfl⟩
  have hzunit : IsUnit (1 + z) := IsNilpotent.isUnit_one_add ⟨2, by rw [pow_two, hzz]⟩
  have hUfact : (1 + z) * (u + w + v) = u + w + q * c + q * d - k := by
    calc (1 + z) * (u + w + v) = u + w + v + z * u + z * w + z * v := by noncomm_ring
      _ = u + w + v + q * c + (q * d - k - v) + 0 := by rw [hzu, hzw, hzv]
      _ = u + w + q * c + q * d - k := by abel
  have hUunit : IsUnit (u + w + q * c + q * d - k) := hUfact ▸ hzunit.mul hMunit
  -- ## `E = g + k` is idempotent
  have hgk : g * k = 0 := hkill g k hgr hkl
  have hkg : k * g = 0 := hkill' k g hkr hgl
  have hEidem : IsIdempotentElem (g + k) := by
    change (g + k) * (g + k) = g + k
    calc (g + k) * (g + k) = g * g + g * k + k * g + k * k := by noncomm_ring
      _ = g + 0 + 0 + k := by rw [hgg, hgk, hkg, hkk]
      _ = g + k := by abel
  -- ## The final identity `A - E - U = (1 - E) X A`
  have hxc : x * c = 0 := hkill x c hxr hfc
  have hxd : x * d = 0 := hkill x d hxr hfd
  have hya : y * a = 0 := hkill' y a hyr hea
  have hyb : y * b = 0 := hkill' y b hyr heb
  have hgy : g * y = 0 := hkill g y hgr hyl
  have hkx : k * x = 0 := hkill' k x hkr hxl
  have hz1 : (x - g * x) * c = 0 := by
    calc (x - g * x) * c = x * c - g * (x * c) := by noncomm_ring
      _ = 0 := by rw [hxc]; noncomm_ring
  have hz2 : (x - g * x) * d = 0 := by
    calc (x - g * x) * d = x * d - g * (x * d) := by noncomm_ring
      _ = 0 := by rw [hxd]; noncomm_ring
  have hz3 : (y - k * y) * a = 0 := by
    calc (y - k * y) * a = y * a - k * (y * a) := by noncomm_ring
      _ = 0 := by rw [hya]; noncomm_ring
  have hz4 : (y - k * y) * b = 0 := by
    calc (y - k * y) * b = y * b - k * (y * b) := by noncomm_ring
      _ = 0 := by rw [hyb]; noncomm_ring
  have hXA : (1 - (g + k)) * (x + y) = (x - g * x) + (y - k * y) := by
    calc (1 - (g + k)) * (x + y) = x + y - g * x - g * y - k * x - k * y := by noncomm_ring
      _ = x + y - g * x - 0 - 0 - k * y := by rw [hgy, hkx]
      _ = (x - g * x) + (y - k * y) := by abel
  have hRHS : (1 - (g + k)) * (x + y) * A
      = (x - g * x) * a + (x - g * x) * b + (y - k * y) * c + (y - k * y) * d := by
    rw [hXA, ← hsum]
    calc ((x - g * x) + (y - k * y)) * (a + b + c + d)
        = (x - g * x) * a + (x - g * x) * b + (x - g * x) * c + (x - g * x) * d
          + ((y - k * y) * a + (y - k * y) * b + (y - k * y) * c + (y - k * y) * d) := by
          noncomm_ring
      _ = (x - g * x) * a + (x - g * x) * b + 0 + 0
          + (0 + 0 + (y - k * y) * c + (y - k * y) * d) := by rw [hz1, hz2, hz3, hz4]
      _ = (x - g * x) * a + (x - g * x) * b + (y - k * y) * c + (y - k * y) * d := by abel
  have hau : a - g - u = (x - g * x) * a := by
    rw [haeq]
    calc (e - g) * x * a = (e * x - g * x) * a := by noncomm_ring
      _ = (x - g * x) * a := by rw [hxl]
  have hbw : b - w = (x - g * x) * b := by
    calc b - w = e * b - p * b := by rw [heb, hw]
      _ = (e - p) * b := by noncomm_ring
      _ = (x - g * x) * b := by rw [hp]; noncomm_ring
  have hcq : c - q * c = (y - k * y) * c := by
    calc c - q * c = (1 - e) * c - q * c := by rw [hfc]
      _ = ((1 - e) - q) * c := by noncomm_ring
      _ = (y - k * y) * c := by rw [hq]; noncomm_ring
  have hdq : d - q * d = (y - k * y) * d := by
    calc d - q * d = (1 - e) * d - q * d := by rw [hfd]
      _ = ((1 - e) - q) * d := by noncomm_ring
      _ = (y - k * y) * d := by rw [hq]; noncomm_ring
  refine ⟨g + k, u + w + q * c + q * d - k, x + y, hEidem, hUunit, ?_⟩
  have hLHS : A - (g + k) - (u + w + q * c + q * d - k)
      = (a - g - u) + (b - w) + (c - q * c) + (d - q * d) := by
    rw [← hsum]; abel
  rw [hLHS, hRHS, hau, hbw, hcq, hdq]

/-- **Weak cleanness passes to matrix rings.** The "in particular" clause of Šter's Proposition
3.3(i): if `R` is weakly clean then so is `Mₙ(R)` for every `n > 0`. Induction on `n`, applying
`weaklyClean_of_corner` to the block-diagonal idempotent `diag(1, 0)` inside
`Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R`, whose two Peirce corners are ring-isomorphic to
`Mₙ(R)` and to `M₁(R) ≅ R`. -/
theorem weaklyClean_matrix {R : Type u} [Ring R] (hR : P_53 R) :
    ∀ n : ℕ, 0 < n → P_53 (Matrix (Fin n) (Fin n) R) := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro _
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      exact P_53.well_defined matrixFin1Equiv.symm hR
    · have ihn := ih hnpos
      have hleft : P_53 (E0_idem (l := Fin n) (m := Fin 1) (R := R)).Corner :=
        P_53.well_defined cornerEquivLeft ihn
      have hright : P_53 (E0_idem (l := Fin n) (m := Fin 1) (R := R)).one_sub.Corner :=
        P_53.well_defined (matrixFin1Equiv.symm.trans cornerEquivRight) hR
      have hglue : P_53 (Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R) :=
        weaklyClean_of_corner (E0_idem (l := Fin n) (m := Fin 1) (R := R)) hleft hright
      exact P_53.well_defined (Matrix.reindexAlgEquiv ℕ R finSumFinEquiv).toRingEquiv hglue

end P53

end DartLean
