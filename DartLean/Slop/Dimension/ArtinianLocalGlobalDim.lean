module

public import DartLean.Slop.QuasiFrobenius.FrobeniusLocal
public import DartLean.Slop.Dimension.LocalFiniteGlobalDimension

/-! # Global dimension of Artinian local rings

`globalDimension_eq_top_of_isArtinianRing_of_isLocalRing`: a left Artinian local ring with a
nonzero nonunit has infinite global dimension (via Walker's theorem), and
`globalDimension_op_eq_top_of_isArtinianRing_op_of_isLocalRing` is the right-handed version.
Helpers: `exists_natCast_ge_of_ne_top`, `exists_ne_zero_not_isUnit_of_isNilpotent`.
-/

@[expose] public section

universe u

namespace DartLean

/-- A global dimension that is not `⊤` is bounded by a natural number. -/
theorem exists_natCast_ge_of_ne_top {x : WithBot ℕ∞} (h : x ≠ ⊤) : ∃ n : ℕ, x ≤ n := by
  induction x using WithBot.recBotCoe with
  | bot => exact ⟨0, bot_le⟩
  | coe a =>
    induction a using ENat.recTopCoe with
    | top => exact absurd rfl h
    | coe m => exact ⟨m, le_rfl⟩

/-- **A left Artinian local ring with nonzero radical has infinite left global dimension.**
Consequence of Walker's theorem (Chatters–Hajarnavis, *Rings with Chain Conditions*, 10.6):
a local Noetherian ring of finite global dimension is a domain modulo its nilpotent
radical, and the radical is torsion, hence zero as the complement of `J` consists of units. -/
theorem globalDimension_eq_top_of_isArtinianRing_of_isLocalRing (S : Type u) [Ring S]
    [IsArtinianRing S] [IsLocalRing S] (hx : ∃ x : S, x ≠ 0 ∧ ¬ IsUnit x) :
    globalDimension.{u} S = ⊤ := by
  by_contra hne
  obtain ⟨n, hn⟩ := exists_natCast_ge_of_ne_top hne
  obtain ⟨K, hK⟩ : IsNilpotent (Ring.jacobson S) := IsSemiprimaryRing.isNilpotent
  have hmem : ∀ x : S, x ∈ Ring.jacobson S ↔ ¬ IsUnit x := fun x => by
    rw [IsLocalRing.jacobson_eq_nonunitsIdeal]; exact IsLocalRing.mem_nonunitsIdeal
  have hsemi : ∀ x : S, (∀ r, x * r * x ∈ Ring.jacobson S) → x ∈ Ring.jacobson S := by
    intro x hx
    by_contra hxJ
    have hu : IsUnit x := by
      by_contra h; exact hxJ ((hmem x).mpr h)
    obtain ⟨u, rfl⟩ := hu
    apply hxJ
    have := hx (↑u⁻¹)
    simpa using this
  obtain ⟨_, htors⟩ := NilRank.isDomain_mod_of_globalDimension_le (R := S) hn
    (Ring.jacobson S) hK hsemi
  obtain ⟨y, hy0, hyu⟩ := hx
  apply hy0
  have hyJ : y ∈ Ring.jacobson S := (hmem y).mpr hyu
  obtain ⟨c, hc, hcx⟩ := htors y hyJ
  have hu : IsUnit c := by
    by_contra h; exact hc ((hmem c).mpr h)
  obtain ⟨u, rfl⟩ := hu
  have := congrArg (fun z => (↑u⁻¹ : S) * z) hcx
  simpa [← mul_assoc] using this

/-- Right-handed version: `Sᵐᵒᵖ` left Artinian. -/
theorem globalDimension_op_eq_top_of_isArtinianRing_op_of_isLocalRing (S : Type u) [Ring S]
    [IsArtinianRing Sᵐᵒᵖ] [IsLocalRing S] (hx : ∃ x : S, x ≠ 0 ∧ ¬ IsUnit x) :
    globalDimension.{u} Sᵐᵒᵖ = ⊤ := by
  obtain ⟨x, hx0, hxu⟩ := hx
  exact globalDimension_eq_top_of_isArtinianRing_of_isLocalRing Sᵐᵒᵖ
    ⟨MulOpposite.op x, by simpa using hx0, by simpa using hxu⟩

/-- A nonzero nilpotent element is a nonzero nonunit. -/
theorem exists_ne_zero_not_isUnit_of_isNilpotent {S : Type u} [Ring S] {x : S} (hx : IsNilpotent x)
    (h0 : x ≠ 0) : ∃ x : S, x ≠ 0 ∧ ¬ IsUnit x := by
  have : Nontrivial S := ⟨x, 0, h0⟩
  exact ⟨x, h0, hx.not_isUnit⟩

end DartLean
