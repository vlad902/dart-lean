module

public import DartLean.RingProperties.P_76.Def
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Finiteness.Basic

@[expose] public section

/-! # Diagonalizing finite relations over a two-sided chain ring -/

namespace DartLean.CompactChainFPF

open MulOpposite

variable {R : Type*} [Ring R]

private def cut {n : ℕ} (j : Fin (n + 1)) :
    (Fin (n + 1) → R) ≃ₗ[R] R × (Fin n → R) where
  toFun x := (x j, j.removeNth x)
  invFun x := j.insertNth x.1 x.2
  left_inv x := by
    ext i
    rcases j.eq_self_or_eq_succAbove i with rfl | ⟨i, rfl⟩ <;> simp [Fin.removeNth]
  right_inv x := by
    ext i <;> simp [Fin.removeNth]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def shear {n : ℕ} (c : Fin n → R) : (R × (Fin n → R)) ≃ₗ[R] (R × (Fin n → R)) where
  toFun x := (x.1, x.2 - x.1 • c)
  invFun x := (x.1, x.2 + x.1 • c)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp [add_smul, sub_add_sub_comm]
  map_smul' r x := by simp [smul_sub, mul_smul]

private theorem exists_pivot {n : ℕ} (h : P_76.right R) (x : Fin (n + 1) → R) :
    ∃ j, ∀ i, ∃ c : R, x i = x j * c := by
  classical
  let J (i : Fin (n + 1)) : Ideal Rᵐᵒᵖ := Ideal.span {op (x i)}
  have key (s : Finset (Fin (n + 1))) (hs : s.Nonempty) :
      ∃ j ∈ s, ∀ i ∈ s, J i ≤ J j := by
    induction s using Finset.induction_on with
    | empty => simp at hs
    | insert a s ha ih =>
      rcases s.eq_empty_or_nonempty with rfl | hn
      · simp
      · obtain ⟨j, hj, hmax⟩ := ih hn
        rcases h (J a) (J j) with hle | hle
        · refine ⟨j, Finset.mem_insert_of_mem hj, fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact hle
          · exact hmax i hi
        · refine ⟨a, Finset.mem_insert_self _ _, fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact le_rfl
          · exact (hmax i hi).trans hle
  obtain ⟨j, _, hj⟩ := key Finset.univ Finset.univ_nonempty
  refine ⟨j, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hj i (Finset.mem_univ _) (Ideal.subset_span (Set.mem_singleton _)))
  exact ⟨c.unop, (congrArg unop hc).symm⟩

private theorem split_of_stable {n : ℕ} (K : Submodule R (R × (Fin n → R)))
    (h : ∀ x ∈ K, (x.1, 0) ∈ K) :
    K = (K.map (LinearMap.fst R R _)).prod (K.map (LinearMap.snd R R _)) := by
  ext x
  constructor
  · exact fun hx => ⟨Submodule.mem_map_of_mem hx, Submodule.mem_map_of_mem hx⟩
  · rintro ⟨⟨y, hy, hyx⟩, ⟨z, hz, hzx⟩⟩
    have hyx' : y.1 = x.1 := hyx
    have hzx' : z.2 = x.2 := hzx
    have hz' : (0, z.2) ∈ K := by
      have := K.sub_mem hz (h z hz)
      change (z.1 - z.1, z.2 - 0) ∈ K at this
      simpa using this
    have hx' := K.add_mem (h y hy) hz'
    change (y.1 + 0, 0 + z.2) ∈ K at hx'
    simpa [hyx', hzx'] using hx'

private theorem cut_diag {n : ℕ} (j : Fin (n + 1)) (a : Fin (n + 1) → R) :
    (Submodule.pi Set.univ (fun i => R ∙ a i)).map (cut j).toLinearMap =
      (R ∙ a j).prod (Submodule.pi Set.univ (fun i => R ∙ a (j.succAbove i))) := by
  ext x
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Submodule.mem_pi.mp hy j (Set.mem_univ _), Submodule.mem_pi.mpr
      (fun i _ => Submodule.mem_pi.mp hy (j.succAbove i) (Set.mem_univ _))⟩
  · intro hx
    refine ⟨(cut j).symm x, Submodule.mem_pi.mpr (fun i _ => ?_), (cut j).apply_symm_apply x⟩
    rcases j.eq_self_or_eq_succAbove i with rfl | ⟨i, rfl⟩
    · simpa [cut] using hx.1
    · simpa [cut] using Submodule.mem_pi.mp hx.2 i (Set.mem_univ _)

private theorem first_mem {n : ℕ} {I : Submodule R R}
    {Q K : Submodule R (R × (Fin n → R))} {x : R × (Fin n → R)}
    (hK : K = Q ⊔ R ∙ x) (hQ : ∀ y ∈ Q, y.1 ∈ I) (hx : x.1 ∈ I) :
    ∀ y ∈ K, y.1 ∈ I := by
  intro y hy
  rw [hK] at hy
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hb
  exact I.add_mem (hQ a ha) (I.smul_mem r hx)

private theorem axis {n : ℕ} {I : Submodule R R} {x : R} {K : Submodule R (R × (Fin n → R))}
    (hI : I = R ∙ x) (h0 : (x, 0) ∈ K) (hK : ∀ y ∈ K, y.1 ∈ I) :
    K = I.prod (K.map (LinearMap.snd R R _)) := by
  have hfull (a : R) (ha : a ∈ I) : (a, 0) ∈ K := by
    rw [hI] at ha
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
    simpa using K.smul_mem r h0
  have hfst : K.map (LinearMap.fst R R (Fin n → R)) = I :=
    le_antisymm (by rintro _ ⟨y, hy, rfl⟩; exact hK y hy)
      (fun a ha => ⟨(a, 0), hfull a ha, rfl⟩)
  calc
    K = (K.map (LinearMap.fst R R _)).prod (K.map (LinearMap.snd R R _)) :=
      split_of_stable K (fun y hy => hfull y.1 (hK y hy))
    _ = _ := by rw [hfst]

private theorem finish {n : ℕ} (K : Submodule R (Fin (n + 1) → R))
    (j : Fin (n + 1)) (e : (Fin (n + 1) → R) ≃ₗ[R] R × (Fin n → R))
    (b : R) (L : Submodule R (Fin n → R))
    (hK : K.map e.toLinearMap = (R ∙ b).prod L)
    (g : (Fin n → R) ≃ₗ[R] (Fin n → R)) (a : Fin n → R)
    (hL : L.map g.toLinearMap = Submodule.pi Set.univ (fun i => R ∙ a i)) :
    ∃ (f : (Fin (n + 1) → R) ≃ₗ[R] (Fin (n + 1) → R)) (v : Fin (n + 1) → R),
      K.map f.toLinearMap = Submodule.pi Set.univ (fun i => R ∙ v i) := by
  refine ⟨(e.trans ((LinearEquiv.refl R R).prodCongr g)).trans (cut j).symm,
    j.insertNth b a, ?_⟩
  have he (x : R × (Fin n → R)) :
      x ∈ (K.map e.toLinearMap).map ((LinearEquiv.refl R R).prodCongr g).toLinearMap ↔
        x ∈ (R ∙ b).prod (Submodule.pi Set.univ (fun i => R ∙ a i)) := by
    rw [hK, ← hL]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy.1, Submodule.mem_map_of_mem hy.2⟩
    · rintro ⟨hx, ⟨y, hy, hxy⟩⟩
      exact ⟨(x.1, y), ⟨hx, hy⟩, Prod.ext rfl hxy⟩
  have hmap : (K.map e.toLinearMap).map ((LinearEquiv.refl R R).prodCongr g).toLinearMap =
      (Submodule.pi Set.univ (fun i => R ∙ j.insertNth b a i)).map (cut j).toLinearMap := by
    ext x
    simpa [cut_diag] using he x
  change K.map ((cut j).symm.toLinearMap.comp
    (((LinearEquiv.refl R R).prodCongr g).toLinearMap.comp e.toLinearMap)) = _
  rw [Submodule.map_comp, Submodule.map_comp, hmap, ← Submodule.map_comp]
  have heq : (cut j).symm.toLinearMap.comp (cut j).toLinearMap =
      LinearMap.id (R := R) (M := Fin (n + 1) → R) := by ext x; simp
  rw [heq, Submodule.map_id]

/-- Finite systems of relations over a two-sided chain ring can be diagonalized by a
change of free basis. This specializes Warfield's elementary divisor theorem. -/
theorem diagonal (hleft : P_76.left R) (hright : P_76.right R) (n : ℕ)
    (K : Submodule R (Fin n → R)) (hK : K.FG) :
    ∃ (f : (Fin n → R) ≃ₗ[R] (Fin n → R)) (a : Fin n → R),
      K.map f.toLinearMap = Submodule.pi Set.univ (fun i => R ∙ a i) := by
  classical
  induction n with
  | zero =>
    exact ⟨LinearEquiv.refl _ _, 0, Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨s, rfl⟩ := hK
    induction s using Finset.induction_on with
    | empty => exact ⟨LinearEquiv.refl _ _, 0, by simp⟩
    | insert x s hx hs =>
      obtain ⟨f, a, hf⟩ := hs
      let K := Submodule.span R (↑(insert x s) : Set (Fin (n + 1) → R))
      have hfg : K.FG := ⟨_, rfl⟩
      obtain ⟨j, hj⟩ := exists_pivot hright (f x)
      let e := f.trans (cut j)
      let J := Submodule.pi Set.univ (fun i => R ∙ a (j.succAbove i))
      let v : R × (Fin n → R) := e x
      have hmap : K.map e.toLinearMap = (R ∙ a j).prod J ⊔ R ∙ v := by
        have hspan : K = (Submodule.span R (↑s : Set (Fin (n + 1) → R))) ⊔ R ∙ x := by
          rw [sup_comm]
          simp [K, Submodule.span_insert]
        change K.map ((cut j).toLinearMap.comp f.toLinearMap) = _
        rw [Submodule.map_comp, hspan, Submodule.map_sup, hf, Submodule.map_sup, cut_diag,
          Submodule.map_span, Set.image_singleton, Submodule.map_span, Set.image_singleton]
        rfl
      rcases hleft (R ∙ v.1) (R ∙ a j) with h | h
      · have hax : (a j, 0) ∈ K.map e.toLinearMap :=
          hmap ▸ (le_sup_left : (R ∙ a j).prod J ≤ _ ⊔ R ∙ v) (show (a j, 0) ∈ (R ∙ a j).prod J from
            ⟨Submodule.mem_span_singleton_self _, J.zero_mem⟩)
        have hall := first_mem hmap (fun _ hy => hy.1)
          (h (Submodule.mem_span_singleton_self v.1))
        have hsplit := axis rfl hax hall
        obtain ⟨g, b, hg⟩ := ih _ ((hfg.map e.toLinearMap).map (LinearMap.snd R R (Fin n → R)))
        exact finish K j e (a j) _ hsplit g b hg
      · choose c hc using fun i : Fin n => hj (j.succAbove i)
        let w := e.trans (shear c)
        have hv : (shear c) v = (v.1, 0) := by
          apply Prod.ext
          · rfl
          change v.2 - v.1 • c = 0
          rw [sub_eq_zero]
          exact funext hc
        have hax : (v.1, 0) ∈ K.map w.toLinearMap := by
          rw [← hv]
          change (shear c) v ∈ K.map ((shear c).toLinearMap.comp e.toLinearMap)
          rw [Submodule.map_comp, hmap]
          exact Submodule.mem_map_of_mem ((le_sup_right : R ∙ v ≤ (R ∙ a j).prod J ⊔ R ∙ v)
            (Submodule.mem_span_singleton_self _))
        have hall (y : R × (Fin n → R)) (hy : y ∈ K.map w.toLinearMap) : y.1 ∈ R ∙ v.1 := by
          change y ∈ K.map ((shear c).toLinearMap.comp e.toLinearMap) at hy
          rw [Submodule.map_comp] at hy
          obtain ⟨z, hz, rfl⟩ := hy
          exact first_mem hmap (fun _ hz => h hz.1) (Submodule.mem_span_singleton_self _) z hz
        have hsplit := axis rfl hax hall
        obtain ⟨g, b, hg⟩ := ih _ ((hfg.map w.toLinearMap).map (LinearMap.snd R R (Fin n → R)))
        exact finish K j w v.1 _ hsplit g b hg

end DartLean.CompactChainFPF
