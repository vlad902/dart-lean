module

public import DartLean.Slop.ChainConditions.CommACCSocleArtinian
public import DartLean.Slop.Socle.MinIdealSocle
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.RingTheorems.T_266

@[expose] public section

universe u

namespace DartLean

/-! # `T_100132` — commutative subdirectly irreducible ring with ACC⊥ is QF

**Citation** (`T_100132/CITE.yaml`): C. Faith, *Rings and Things and a Fine Array of Twentieth
Century Associative Algebra*, AMS Math. Surveys and Monographs 65 (1999), Corollary 7.11
(Shizhong [91]), p. 140: a commutative subdirectly irreducible ring with ACC on annihilators is
quasi-Frobenius.

**Statement vs entry.**  The theorem is the entry; only `P_89.left` is used
(`T_100132_left`), which is equivalent to `P_89.right` for a commutative ring.

Proof: the monolith `M` of a commutative s.i. ring is the minimum nonzero ideal, hence the socle,
simple (so f.g.) and essential; Faith 7.10 (`CommACCSocle.isArtinianRing_of_comm_of_acc_of_socle`)
makes `R` Artinian.  `R` is local: a non-unit `x` of an Artinian ring is a zero divisor, so
`ann(x) ≠ 0` contains `M`, i.e. `x ∈ ann(M)`, a proper ideal.  A commutative local Artinian ring
with simple socle is QF (`T_266`). -/

variable {R : Type u} [Ring R]

/-- Left-handed form of `T_100132`: only `P_89.left` is used. -/
theorem T_100132_left (hc : P_1 R) (hsi : P_178 R) (hacc : P_89.left R) : P_19 R := by
  obtain ⟨I, hI, hImin⟩ := hsi
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hc
  have hinj : Function.Injective (TwoSidedIdeal.asIdeal (R := R)) := fun a b h =>
    TwoSidedIdeal.orderIsoIsTwoSided.injective (Subtype.ext h)
  set M : Ideal R := I.asIdeal with hM
  have hMne : M ≠ ⊥ := fun h => hI (hinj (by rw [← hM, h, TwoSidedIdeal.bot_asIdeal]))
  have hmin : ∀ K : Ideal R, K ≠ ⊥ → M ≤ K := by
    intro K hK
    obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    have hKne : K.toTwoSided ≠ ⊥ := by
      intro h
      have hx : x ∈ K.toTwoSided := Ideal.mem_toTwoSided.mpr hxK
      rw [h, TwoSidedIdeal.mem_bot] at hx
      exact hx0 hx
    intro y hy
    exact Ideal.mem_toTwoSided.mp (hImin _ hKne (TwoSidedIdeal.mem_asIdeal.mp hy))
  obtain ⟨s, hsM, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMne
  have hspan : Ideal.span {s} = M :=
    le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr hsM)
      (hmin _ (by rwa [ne_eq, Ideal.span_singleton_eq_bot]))
  have hsoc : Ring.socle R = M := socle_eq_of_isLeast M hMne hmin
  have hfg : P_99.left R := by
    change (Ring.socle R).FG
    rw [hsoc, ← hspan]
    exact ⟨{s}, by simp⟩
  have hart : IsArtinianRing R := CommACCSocle.isArtinianRing_of_comm_of_acc_of_socle hc hacc
    (P_101_of_isLeast M hMne hmin) hfg
  -- every non-unit kills `s`
  have hnu : ∀ x : R, ¬ IsUnit x → s * x = 0 := by
    intro x hx
    rw [IsArtinianRing.isUnit_iff_isRightRegular, isRightRegular_iff_left_eq_zero_of_mul] at hx
    push Not at hx
    obtain ⟨y, hyx, hy0⟩ := hx
    have hle : M ≤ leftAnnihilator {x} := hmin _ fun h => hy0 (by
      have : y ∈ leftAnnihilator {x} := mem_leftAnnihilator_singleton.mpr hyx
      rwa [h, Submodule.mem_bot] at this)
    exact mem_leftAnnihilator_singleton.mp (hle hsM)
  have : Nontrivial R := ⟨⟨s, 0, hs0⟩⟩
  have hloc : IsLocalRing R := IsLocalRing.of_nonunits_add fun a b ha hb hab => by
    have h0 : s * (a + b) = 0 := by rw [mul_add, hnu a ha, hnu b hb, add_zero]
    exact hs0 (hab.mul_left_eq_zero.mp h0)
  exact T_266 ⟨Or.inl hart, hc, hloc, Or.inl (P_98_of_isLeast M hMne hmin)⟩

/-- **T_100132** (not a DaRT `LOG` id; rule in `T_100132/LOG.yaml`): Faith, *Rings and Things*,
Corollary 7.11 (Shizhong) — a commutative subdirectly irreducible ring with ACC on annihilators is
quasi-Frobenius. -/
@[dart_ring_theorem]
theorem T_100132 : P_1 R ∧ P_178 R ∧ (P_89.left R ∧ P_89.right R) → P_19 R :=
  fun ⟨hc, hsi, ⟨hacc, _⟩⟩ => T_100132_left hc hsi hacc

end DartLean
