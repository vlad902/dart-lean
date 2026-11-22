module

public import DartLean.Slop.Socle.SplittingSet
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingProperties.P_39.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100971` — Baer ∧ semi-Artinian (left) ⟹ orthogonally finite

Own argument.

**Proof.** A left semi-Artinian ring has no nonempty splitting set (a set of nonzero elements,
each the sum of two orthogonal idempotents of the set:
`IsSplittingSet.eq_empty_of_semiArtinian`, `DartLean/Slop/Socle/SplittingSet.lean`). So it suffices
that a Baer ring with an infinite orthogonal family of nonzero idempotents has one. Take `T` = the
idempotents `g` such that the corner `gRg` contains an `ℕ`-indexed orthogonal family `(fₙ)` of
nonzero idempotents; `1 ∈ T`. Split such a `g`: let `Z = {z | f₂ₖ z = 0 ∀ k}`; Baer gives
`l(Z) = R e` with `e² = e`. Then `f₂ₖ e = f₂ₖ` (`f₂ₖ ∈ l(Z)`), `e f₂ₖ₊₁ = 0` and `e (1 - g) = 0`
(`f₂ₖ₊₁, 1 - g ∈ Z`). Put `c = g e` and `d = g - g e`: orthogonal idempotents of `gRg` with
`c + d = g`, and `(c f₂ₖ)` in `cRc`, `(f₂ₖ₊₁ d)` in `dRd` are orthogonal families of nonzero
idempotents (`f₂ₖ (c f₂ₖ) = f₂ₖ`, `(f₂ₖ₊₁ d) f₂ₖ₊₁ = f₂ₖ₊₁`). So `c, d ∈ T`. This inlines the
fact that corners of Baer rings are Baer (Birkenmeier–Park–Rizvi, *Extensions of Rings and
Modules* (2013), Theorem 3.1.8). Only the left-annihilator form of Baer is used, and
nontriviality is not used.
-/

namespace BaerSemiArtinian

variable {R : Type u} [Ring R]

/-- The idempotents `g` whose corner `gRg` contains an `ℕ`-indexed orthogonal family of nonzero
idempotents. -/
def treeSet (R : Type u) [Ring R] : Set R :=
  {g | g * g = g ∧ ∃ f : ℕ → R, OrthogonalIdempotents f ∧ (∀ n, f n ≠ 0) ∧
    ∀ n, g * f n = f n ∧ f n * g = f n}

theorem ortho_eq {f : ℕ → R} (hf : OrthogonalIdempotents f) (i j : ℕ) :
    f i * f j = if i = j then f i else 0 := by
  split_ifs with h
  · subst h; exact (hf.idem i).eq
  · exact hf.ortho h

/-- In a Baer ring, `treeSet R` is a splitting set. -/
theorem isSplittingSet_treeSet (hb : P_7 R) : IsSplittingSet (treeSet R) := by
  rintro g ⟨hgg, f, hf, hf0, hfg⟩
  refine ⟨fun h0 => hf0 0 (by rw [← (hfg 0).1, h0, zero_mul]), ?_⟩
  set Z : Set R := {z | ∀ k, f (2 * k) * z = 0} with hZ
  obtain ⟨e, he, hspan⟩ := (P7.isCompl_iff_eq_span _).mp (hb Z)
  have he' : e * e = e := he.eq
  have hfe : ∀ k, f (2 * k) * e = f (2 * k) := by
    intro k
    have hmem : f (2 * k) ∈ leftAnnihilator Z := by
      rw [mem_leftAnnihilator]; intro z hz; exact hz k
    rw [hspan] at hmem
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
    rw [← ha, mul_assoc, he']
  have heZ : ∀ z ∈ Z, e * z = 0 := by
    have : e ∈ leftAnnihilator Z := hspan ▸ Ideal.mem_span_singleton_self e
    exact (mem_leftAnnihilator.mp this)
  have hef : ∀ k, e * f (2 * k + 1) = 0 := fun k => heZ _ fun j => hf.ortho (by omega)
  have heg : e * g = e := by
    have := heZ (1 - g) fun k => by rw [mul_sub, mul_one, (hfg _).2, sub_self]
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this.symm
  set c := g * e with hc
  set d := g - g * e with hd
  have hcc : c * c = c := by rw [hc, mul_assoc, ← mul_assoc e, heg, he']
  have hcg : c * g = c := by rw [hc, mul_assoc, heg]
  have hgc : g * c = c := by rw [hc, ← mul_assoc, hgg]
  have hcd : c * d = 0 := by rw [hd, ← hc, mul_sub, hcg, hcc, sub_self]
  have hdc : d * c = 0 := by rw [hd, ← hc, sub_mul, hgc, hcc, sub_self]
  have hdd : d * d = d := by
    rw [hd, ← hc, mul_sub, sub_mul, sub_mul, hgg, hgc, hcg, hcc]; abel
  have hfc : ∀ k, f (2 * k) * c = f (2 * k) := by
    intro k; rw [hc, ← mul_assoc, (hfg _).2, hfe]
  have hcf : ∀ k, c * f (2 * k + 1) = 0 := by
    intro k; rw [hc, mul_assoc, hef, mul_zero]
  have hdf : ∀ k, d * f (2 * k + 1) = f (2 * k + 1) := by
    intro k; rw [hd, ← hc, sub_mul, hcf, (hfg _).1, sub_zero]
  have O := ortho_eq hf
  refine ⟨c, ⟨hcc, fun k => c * f (2 * k), ⟨fun k => ?_, fun i j hij => ?_⟩, fun k h0 => ?_,
    fun k => ⟨?_, ?_⟩⟩, d, ⟨hdd, fun k => f (2 * k + 1) * d, ⟨fun k => ?_, fun i j hij => ?_⟩,
    fun k h0 => ?_, fun k => ⟨?_, ?_⟩⟩, hcc, hdd, hcd, hdc, by rw [hd]; abel⟩
  · change c * f (2 * k) * (c * f (2 * k)) = c * f (2 * k)
    rw [mul_assoc, ← mul_assoc (f _), hfc, O]; simp
  · change c * f (2 * i) * (c * f (2 * j)) = 0
    rw [mul_assoc, ← mul_assoc (f _), hfc, O]; simp [show ¬ 2 * i = 2 * j by omega]
  · simp only at h0
    apply hf0 (2 * k)
    rw [← (hf.idem _).eq]
    nth_rw 1 [← hfc k]
    rw [mul_assoc, h0, mul_zero]
  · rw [← mul_assoc, hcc]
  · rw [mul_assoc, hfc]
  · change f (2 * k + 1) * d * (f (2 * k + 1) * d) = f (2 * k + 1) * d
    rw [mul_assoc, ← mul_assoc d, hdf, ← mul_assoc, (hf.idem _).eq]
  · change f (2 * i + 1) * d * (f (2 * j + 1) * d) = 0
    rw [mul_assoc, ← mul_assoc d, hdf, ← mul_assoc, O]
    simp only [show ¬ 2 * i + 1 = 2 * j + 1 by omega, ite_false, zero_mul]
  · simp only at h0
    apply hf0 (2 * k + 1)
    rw [← (hf.idem _).eq]
    nth_rw 2 [← hdf k]
    rw [← mul_assoc, h0, zero_mul]
  · rw [← mul_assoc, hdf]
  · rw [mul_assoc, hdd]

end BaerSemiArtinian

/-- **`T_100971`**: a Baer, left semi-Artinian ring is orthogonally finite. -/
@[dart_ring_theorem]
theorem T_100971 {R : Type u} [Ring R] : P_7 R ∧ P_177.left R → P_39 R := by
  rintro ⟨hb, hsa⟩ ⟨f, hf, hf0⟩
  have h1 : (1 : R) ∈ BaerSemiArtinian.treeSet R :=
    ⟨one_mul 1, f, hf, hf0, fun n => ⟨one_mul _, mul_one _⟩⟩
  rw [(BaerSemiArtinian.isSplittingSet_treeSet hb).eq_empty_of_semiArtinian hsa] at h1
  exact h1

/-- **Mirror of `T_100971`**: a Baer, right semi-Artinian ring is orthogonally finite. -/
theorem T_100971_mirror {R : Type u} [Ring R] : P_7 R ∧ P_177.right R → P_39 R := by
  rintro ⟨hb, hsa⟩
  exact (SymmetricRingProperty.symmetric_iff R P_39).mpr
    (T_100971 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff R P_7).mp hb, hsa⟩)

end DartLean
