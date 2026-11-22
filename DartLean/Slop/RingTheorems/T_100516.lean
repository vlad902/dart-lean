module

public import DartLean.RingProperties.P_2.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.RingProperties.P_37.Def
public import DartLean.Slop.RingProperties.P_99.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100516` — a semiprime ring with only trivial idempotents has finitely generated socle

**Citation:** T. Y. Lam, *A First Course in Noncommutative Rings* (DaRT `PUB_000002`),
Brauer's Lemma (10.22) and Corollary (10.23), p. 162 (`T_100516/CITE.yaml`): in a semiprime
ring every minimal left ideal is `Re` for an idempotent `e`.

Proof: if the only idempotents are `0` and `1`, a minimal left ideal `U = Re` has `e = 1`, so
`U = R`; then `R` is a simple left module over itself, i.e. a division ring.  Hence the socle is
either `0` (no minimal left ideals) or all of `R`, and is finitely generated either way.
`brauer_eq_top` below is Brauer's argument, specialised to trivial idempotents.

**Strengthening.** This was proposed (via a Noetherian, analytically unramified, hence reduced,
local ring) as "Noetherian ∧ analytically unramified ⟹ simple-injective ∧ finitely generated
socle".  That row is already derivable in DaRT (`T_100239` gives reduced, `T_100070` gives
simple-injective, Noetherian gives finitely generated socle).  So we prove instead the much more
general "semiprime ∧ strongly connected ⟹ finitely generated socle" (both sides): no Noetherian,
local, or commutativity hypothesis.  Its companion "semiprime ∧ strongly connected ∧ nonzero
socle ⟺ division ring" is `T_100517`. -/

variable {R : Type u} [Ring R]

/-- **Brauer's lemma with trivial idempotents.** In a semiprime ring whose only idempotents are
`0` and `1`, every minimal left ideal is the whole ring. -/
theorem brauer_eq_top (S : Type u) [Ring S] (hsp : P_11 S) (h37 : P_37 S) {U : Ideal S}
    (hU : IsAtom U) : U = ⊤ := by
  obtain ⟨a, haU, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU.1
  have hsp' : ∀ a : S, (∀ r : S, a * r * a = 0) → a = 0 := hsp
  obtain ⟨r, hr⟩ : ∃ r : S, a * r * a ≠ 0 := by
    by_contra h
    push Not at h
    exact ha0 (hsp' a h)
  set y := r * a with hy
  have hyU : y ∈ U := U.smul_mem r haU
  have hay : a * y ≠ 0 := by rwa [hy, ← mul_assoc]
  let g : S →ₗ[S] S := LinearMap.toSpanSingleton S S y
  have hg : ∀ s, g s = s * y := fun s => rfl
  -- `U y = U` by minimality.
  have hLU : Submodule.map g U ≤ U := by
    rintro _ ⟨s, hs, rfl⟩
    rw [hg]
    exact U.smul_mem s hyU
  have hL0 : Submodule.map g U ≠ ⊥ := fun h => hay (by
    have : g a ∈ Submodule.map g U := Submodule.mem_map_of_mem haU
    rw [h, Submodule.mem_bot, hg] at this
    exact this)
  have hLeq : Submodule.map g U = U := ((hU.le_iff).mp hLU).resolve_left hL0
  obtain ⟨e, heU, hey⟩ : ∃ e ∈ U, e * y = y := by
    have : y ∈ Submodule.map g U := by rw [hLeq]; exact hyU
    obtain ⟨e, he, hge⟩ := this
    exact ⟨e, he, hge⟩
  -- `{s ∈ U | s y = 0}` is a proper left subideal of `U`, hence zero.
  have hK : U ⊓ LinearMap.ker g = ⊥ := by
    refine ((hU.le_iff).mp inf_le_left).resolve_right fun h => hay ?_
    have : a ∈ U ⊓ LinearMap.ker g := by rw [h]; exact haU
    exact (LinearMap.mem_ker.mp (Submodule.mem_inf.mp this).2)
  have hee : IsIdempotentElem e := by
    have hmem : e * e - e ∈ U ⊓ LinearMap.ker g := by
      refine Submodule.mem_inf.mpr ⟨sub_mem (U.smul_mem e heU) heU, ?_⟩
      rw [LinearMap.mem_ker, hg, sub_mul, mul_assoc, hey, hey, sub_self]
    rw [hK, Submodule.mem_bot, sub_eq_zero] at hmem
    exact hmem
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hey
    exact hay (by rw [← hey, mul_zero])
  rcases h37 e hee with h | h
  · exact absurd h he0
  · exact Ideal.eq_top_of_isUnit_mem U heU (h ▸ isUnit_one)

/-- If `⊤` is a minimal left ideal, the ring is a division ring. -/
theorem P_2_of_isAtom_top (S : Type u) [Ring S] (h : IsAtom (⊤ : Ideal S)) : P_2 S := by
  have hnt : Nontrivial S := by
    refine ⟨⟨0, 1, fun h01 => h.1 ?_⟩⟩
    exact (Submodule.eq_bot_iff _).mpr fun x _ => by rw [← mul_one x, ← h01, mul_zero]
  -- every nonzero element has a left inverse
  have hli : ∀ x : S, x ≠ 0 → ∃ c : S, c * x = 1 := by
    intro x hx
    have hne : Ideal.span {x} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact hx
    have htop : Ideal.span {x} = ⊤ := by
      by_contra hne'
      exact hne (h.2 _ (lt_top_iff_ne_top.mpr hne'))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : S) ∈ _)
    exact ⟨c, hc⟩
  refine ⟨hnt, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := hli x hx
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hc
    exact zero_ne_one hc
  obtain ⟨d, hd⟩ := hli c hc0
  have hdx : d = x := by
    calc d = d * (c * x) := by rw [hc, mul_one]
      _ = x := by rw [← mul_assoc, hd, one_mul]
  subst hdx
  exact ⟨⟨d, c, hd, hc⟩, rfl⟩

/-- In a semiprime ring with only trivial idempotents the left socle is `⊥` or `⊤`. -/
theorem socle_eq_bot_or_top (S : Type u) [Ring S] (hsp : P_11 S) (h37 : P_37 S) :
    Ring.socle S = ⊥ ∨ Ring.socle S = ⊤ := by
  by_cases hU : ∃ U : Ideal S, IsAtom U
  · obtain ⟨U, hU⟩ := hU
    right
    refine eq_top_iff.mpr ?_
    rw [← brauer_eq_top S hsp h37 hU, socle_eq_sSup_atoms]
    exact le_sSup hU
  · left
    push Not at hU
    rw [socle_eq_sSup_atoms]
    exact sSup_eq_bot.mpr fun U hU' => absurd hU' (hU U)

theorem P_99_left_of_P_11_of_P_37 (S : Type u) [Ring S] (hsp : P_11 S) (h37 : P_37 S) :
    P_99.left S := by
  change (Ring.socle S).FG
  rcases socle_eq_bot_or_top S hsp h37 with h | h
  · rw [h]
    exact Submodule.fg_bot
  · rw [h]
    exact Module.Finite.fg_top

/-- **T_100516** (DaRT side codes `0 ∧ 0 ⟹ 1`): a semiprime ring whose only idempotents are `0`
and `1` has finitely generated left and right socle. -/
@[dart_ring_theorem]
theorem T_100516 :
    P_11 R ∧ P_37 R → P_99.left R ∧ P_99.right R :=
  fun ⟨hsp, h37⟩ => ⟨P_99_left_of_P_11_of_P_37 R hsp h37,
    P_99_left_of_P_11_of_P_37 Rᵐᵒᵖ ((SymmetricRingProperty.symmetric_iff' R P_11).mp hsp)
      ((SymmetricRingProperty.symmetric_iff' R P_37).mp h37)⟩

end DartLean
