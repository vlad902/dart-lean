module

public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.Completion.LinearCompact

@[expose] public section

namespace DartLean.AnnihilatorAvoidance

/-! # Annihilator kernels in a linearly compact left ideal

Take a maximal solvable system of equations whose witnesses bound all its kernels
from below. If every kernel is nonzero, the common kernel is nonzero and the system
can be enlarged.
-/

variable {R : Type*} [Ring R]

/-- The kernel in `U` of right multiplication by `p`. -/
def cut (U : Ideal R) (p : R) : Ideal R :=
  U ⊓ leftAnnihilator {p}

theorem mem_cut {U : Ideal R} {p x : R} : x ∈ cut U p ↔ x ∈ U ∧ x * p = 0 :=
  and_congr_right (fun _ => mem_leftAnnihilator_singleton)

/-- A linearly compact left ideal with comparable internal kernels and nonzero products
between every pair of its nonzero subideals admits an injective right multiplication by
one of its elements. -/
theorem exists_cut_eq_bot {U : Ideal R} (hLC : IsLinearlyCompact R U) (hU : U ≠ ⊥)
    (hchain : ∀ p ∈ U, ∀ q ∈ U, cut U p ≤ cut U q ∨ cut U q ≤ cut U p)
    (hprod : ∀ X Y : Ideal R, X ≤ U → Y ≤ U → X ≠ ⊥ → Y ≠ ⊥ →
      ∃ x ∈ X, ∃ y ∈ Y, x * y ≠ 0) : ∃ p ∈ U, cut U p = ⊥ := by
  classical
  by_contra! hne
  -- Store each equation together with the condition that its value has a witness in its kernel.
  let L : Set (Set (R × R)) := {F |
    (∀ e ∈ F, e.1 ∈ U ∧ ∃ x ∈ cut U e.1, x * e.2 ≠ 0) ∧
    ∃ z ∈ U, ∀ e ∈ F, z * e.1 = e.2}
  let K (F : Set (R × R)) : Ideal R := U ⊓ leftAnnihilator (Prod.fst '' F)
  have memK {F : Set (R × R)} {x : R} : x ∈ K F ↔ x ∈ U ∧ ∀ e ∈ F, x * e.1 = 0 := by
    constructor
    · intro hx
      exact ⟨hx.1, fun e he => hx.2 e.1 (Set.mem_image_of_mem _ he)⟩
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      rintro _ ⟨e, he, rfl⟩
      exact h e he
  have hL : (∅ : Set (R × R)) ∈ L := ⟨by simp, ⟨0, U.zero_mem, by simp⟩⟩
  obtain ⟨F, _, hF⟩ := zorn_subset_nonempty L (fun C hCL hC _ => by
    -- The solution cosets of the systems in the chain are downward directed.
    have hex (G : C) : ∃ z : U, ∀ e ∈ G.val, (z : R) * e.1 = e.2 := by
      obtain ⟨z, hzU, hz⟩ := (hCL G.property).2
      exact ⟨⟨z, hzU⟩, hz⟩
    choose z hz using hex
    let N (G : C) : Submodule R U := Submodule.comap (U : Submodule R R).subtype (K G.val)
    have restrict (G H : C) (h : G.val ⊆ H.val) :
        z H - z G ∈ N G ∧ N H ≤ N G := by
      constructor
      · change (↑(z H - z G) : R) ∈ K G.val
        refine memK.mpr ⟨(z H - z G).property, fun e he => ?_⟩
        change ((z H : R) - (z G : R)) * e.1 = 0
        rw [sub_mul, hz H e (h he), hz G e he, sub_self]
      · intro x hx
        change (x : R) ∈ K H.val at hx
        change (x : R) ∈ K G.val
        exact memK.mpr ⟨x.property, fun e he => (memK.mp hx).2 e (h he)⟩
    obtain ⟨y, hy⟩ := hLC.of_directed N z (fun G H => by
      obtain h | h := hC.total G.property H.property
      · exact ⟨H, restrict G H h, restrict H H (fun _ h => h)⟩
      · exact ⟨G, restrict G G (fun _ h => h), restrict H G h⟩)
    refine ⟨⋃₀ C, ⟨?_, ⟨y, y.property, ?_⟩⟩, fun G hG => Set.subset_sUnion_of_mem hG⟩
    · intro e he
      obtain ⟨G, hG, heG⟩ := Set.mem_sUnion.mp he
      exact (hCL hG).1 e heG
    · intro e he
      obtain ⟨G, hG, heG⟩ := Set.mem_sUnion.mp he
      have hmem : ((y : R) - (z ⟨G, hG⟩ : R)) ∈ K G := hy ⟨G, hG⟩
      have hh := (memK.mp hmem).2 e heG
      rwa [sub_mul, hz ⟨G, hG⟩ e heG, sub_eq_zero] at hh) _ hL
  obtain ⟨z, hzU, hz⟩ := hF.prop.2
  -- Each equation has a witness outside the kernel of right multiplication by z.
  have hcut : cut U z ≤ K F := by
    intro x hx
    refine memK.mpr ⟨(mem_cut.mp hx).1, fun e he => ?_⟩
    obtain ⟨hp, t, ht, ht0⟩ := hF.prop.1 e he
    have htz : t ∉ cut U z := fun ht' => ht0 (by rw [← hz e he, ← mul_assoc, (mem_cut.mp ht').2, zero_mul])
    rcases hchain z hzU e.1 hp with h | h
    · exact (mem_cut.mp (h hx)).2
    · exact (htz (h ht)).elim
  have hK0 : K F ≠ ⊥ := fun h => hne z hzU (le_bot_iff.mp (h ▸ hcut))
  -- A nonzero perturbation inside the common kernel gives a new witnessed equation.
  obtain ⟨y₀, hy₀, p, hp, hy₀p⟩ :=
    hprod (K F) U (fun _ hx => (memK.mp hx).1) le_rfl hK0 hU
  let I : Ideal R := Submodule.span R {y₀ * p}
  have hI : I ≤ U := Submodule.span_le.mpr (by simpa using U.mul_mem_left y₀ hp)
  have hI0 : I ≠ ⊥ := by simpa [I, Submodule.span_singleton_eq_bot] using hy₀p
  obtain ⟨x, hx, v, hv, hxv⟩ := hprod (cut U p) I inf_le_left hI (hne p hp) hI0
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hv
  let y := r * y₀
  have hy : y ∈ K F := (K F).mul_mem_left r hy₀
  have hxyp : x * (y * p) ≠ 0 := by
    change r * (y₀ * p) = v at hr
    simpa only [y, mul_assoc, hr] using hxv
  have hnew : ∃ z' ∈ U, (∀ e ∈ F, z' * e.1 = e.2) ∧ x * (z' * p) ≠ 0 := by
    by_cases h : x * (z * p) = 0
    · refine ⟨z + y, U.add_mem hzU (memK.mp hy).1, fun e he => ?_, ?_⟩
      · rw [add_mul, hz e he, (memK.mp hy).2 e he, add_zero]
      · rwa [add_mul, mul_add, h, zero_add]
    · exact ⟨z, hzU, hz, h⟩
  obtain ⟨z', hz'U, hz', hxz'⟩ := hnew
  have hins : insert (p, z' * p) F ∈ L := by
    refine ⟨fun e he => ?_, ⟨z', hz'U, fun e he => ?_⟩⟩
    · rcases Set.mem_insert_iff.mp he with rfl | he
      · exact ⟨hp, x, hx, hxz'⟩
      · exact hF.prop.1 e he
    · rcases Set.mem_insert_iff.mp he with rfl | he
      · rfl
      · exact hz' e he
  have heq := hF.eq_of_le hins (Set.subset_insert (p, z' * p) F)
  have hpF : (p, z' * p) ∈ F := heq ▸ Set.mem_insert (p, z' * p) F
  exact hy₀p ((memK.mp hy₀).2 _ hpF)

end DartLean.AnnihilatorAvoidance
