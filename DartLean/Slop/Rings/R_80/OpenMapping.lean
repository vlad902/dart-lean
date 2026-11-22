module

public import DartLean.Slop.Rings.R_80.Def
public import DartLean.Slop.Completion.SequenceSpaceLinearCompact

@[expose] public section

/-! # Open mapping for O'Meara's algebra: inverses of bijective elements stay in `B`

`B = R_80.sub prm` is the algebra of *continuous* operators on `Z = X × Y` (`X = F^ℕ` with the
product topology, `Y = F^(ℕ)` discrete).  If `f ∈ B` is bijective, its inverse is again in `B`:

1. for finite `S`, `E := {x ∈ X | (x, 0) ∈ f(X_S × 0)}` (`X_S` = vectors vanishing on `S`) is
   *closed* in `X` — linear compactness of `F^ℕ` (`SeqLC.exists_mem_iInf_of_open`), using that
   each row of `f` reads only finitely many coordinates;
2. `X / E` has countable dimension, since `Z = f(X_S × 0) + f(F^S × Y)` (`f` is onto);
3. so `E` is open (`SeqLC.exists_van_le_of_closed`): `E ⊇ X_N`, i.e. `f⁻¹(X_N × 0) ⊆ X_S × 0`,
   which is exactly the row-finiteness / finite-entries condition on `f⁻¹`.
-/

namespace DartLean

namespace R_80

universe u

variable {prm : R_80.Param.{u}}

/-- Vectors of `X` vanishing on the finite set `S`. -/
noncomputable def Kx (prm : R_80.Param.{u}) (S : Finset ℕ) : Submodule (F_80 prm) (X_80 prm) :=
  ⨅ j ∈ S, LinearMap.ker (LinearMap.proj (R := F_80 prm) (φ := fun _ : ℕ => F_80 prm) j)

theorem mem_Kx {S : Finset ℕ} {k : X_80 prm} : k ∈ Kx prm S ↔ ∀ j ∈ S, k j = 0 := by
  simp [Kx]

/-- `f(X_S × 0)`, as a subspace of `Z`. -/
noncomputable def imK (f : E_80 prm) (S : Finset ℕ) : Submodule (F_80 prm) (Z_80 prm) :=
  (Kx prm S).map (f ∘ₗ LinearMap.inl (F_80 prm) (X_80 prm) (Y_80 prm))

/-- `E = {x | (x, 0) ∈ f(X_S × 0)}`. -/
noncomputable def Ex (f : E_80 prm) (S : Finset ℕ) : Submodule (F_80 prm) (X_80 prm) :=
  (imK f S).comap (LinearMap.inl (F_80 prm) (X_80 prm) (Y_80 prm))

theorem mem_Ex {f : E_80 prm} {S : Finset ℕ} {x : X_80 prm} :
    x ∈ Ex f S ↔ ∃ k, (∀ j ∈ S, k j = 0) ∧ f (k, 0) = (x, 0) := by
  simp [Ex, imK, mem_Kx]

/-- Every finite set of naturals is bounded by some `N` (after a shift by `1`). -/
theorem exists_bound (P : Finset ℕ) : ∃ N, 0 < N ∧ ∀ j ∈ P, j + 1 < N :=
  ⟨P.sup id + 2, by omega, fun j hj => by have := Finset.le_sup (f := id) hj; simp at this; omega⟩

/-- **Step 1: `E` is closed.** -/
theorem Ex_closed {f : E_80 prm} (hf : f ∈ sub prm) (S : Finset ℕ) (x : X_80 prm)
    (hx : ∀ n, SeqLC.Approx (Ex f S) n x) : x ∈ Ex f S := by
  classical
  -- encode `(t, k)` as `v` with `v 0 = t`, `v (j+1) = k j`
  let sh : (ℕ → F_80 prm) →ₗ[F_80 prm] X_80 prm := LinearMap.funLeft (F_80 prm) (F_80 prm) Nat.succ
  let G : (ℕ → F_80 prm) →ₗ[F_80 prm] Z_80 prm :=
    f ∘ₗ LinearMap.inl (F_80 prm) (X_80 prm) (Y_80 prm) ∘ₗ sh -
      (LinearMap.proj (R := F_80 prm) (φ := fun _ : ℕ => F_80 prm) 0).smulRight
        ((x, 0) : Z_80 prm)
  have hG : ∀ v, G v = f (sh v, 0) - v 0 • (x, 0) := fun v => rfl
  let L : ℕ → Submodule (F_80 prm) (ℕ → F_80 prm) := fun m =>
    (⨅ j ∈ S, LinearMap.ker (LinearMap.proj (R := F_80 prm) (φ := fun _ : ℕ => F_80 prm)
      (j + 1))) ⊓
    LinearMap.ker (LinearMap.snd (F_80 prm) (X_80 prm) (Y_80 prm) ∘ₗ G) ⊓
    ⨅ i ∈ Finset.range m, LinearMap.ker
      ((LinearMap.proj (R := F_80 prm) (φ := fun _ : ℕ => F_80 prm) i) ∘ₗ
        LinearMap.fst (F_80 prm) (X_80 prm) (Y_80 prm) ∘ₗ G)
  have hmemL : ∀ m v, v ∈ L m ↔ (∀ j ∈ S, v (j + 1) = 0) ∧ (G v).2 = 0 ∧
      ∀ i < m, (G v).1 i = 0 := by
    intro m v
    simp [L, and_assoc]
  have hL : Antitone L := fun a b hab v hv => by
    rw [hmemL] at hv ⊢
    exact ⟨hv.1, hv.2.1, fun i hi => hv.2.2 i (lt_of_lt_of_le hi hab)⟩
  have hopen : ∀ m, ∃ N, ∀ v : ℕ → F_80 prm, (∀ j < N, v j = 0) → v ∈ L m := by
    intro m
    obtain ⟨Sf, -, hSf, -⟩ := hf.2
    choose Srow hSrow using hf.1
    obtain ⟨N, hN0, hN⟩ := exists_bound (S ∪ Sf ∪ (Finset.range m).biUnion Srow)
    refine ⟨N, fun v hv => (hmemL m v).mpr ⟨fun j hj => hv _ (hN j (by simp [hj])), ?_, ?_⟩⟩
    · have hv0 : v 0 = 0 := hv 0 hN0
      have h2 : (f (sh v, 0)).2 = 0 := hSf _ fun j hj => hv (j + 1) (hN j (by simp [hj]))
      simp [hG, hv0, h2]
    · intro i hi
      have hv0 : v 0 = 0 := hv 0 hN0
      have h1 : (f (sh v, 0)).1 i = 0 := hSrow i _ fun j hj =>
        hv (j + 1) (hN j (by simp only [Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_range]; exact Or.inr ⟨i, hi, hj⟩))
      simp [hG, hv0, h1]
  have hne : ∀ m, ∃ v ∈ L m, v 0 = 1 := by
    intro m
    obtain ⟨e, he, hxe⟩ := hx m
    obtain ⟨k, hkS, hk⟩ := mem_Ex.mp he
    let v : ℕ → F_80 prm := fun j => if j = 0 then 1 else k (j - 1)
    have hsh : sh v = k := funext fun j => by simp [sh, v, LinearMap.funLeft]
    refine ⟨v, (hmemL m v).mpr ⟨fun j hj => by simp [v, hkS j hj], ?_, fun i hi => ?_⟩, by simp [v]⟩
    · rw [hG, hsh, hk]; simp [v]
    · rw [hG, hsh, hk]; simp [v, hxe i hi]
  obtain ⟨v, hv, hv0⟩ := SeqLC.exists_mem_iInf_of_open L hL hopen hne
  refine mem_Ex.mpr ⟨sh v, fun j hj => ((hmemL 0 v).mp (hv 0)).1 j hj, ?_⟩
  have h2 : (G v).2 = 0 := ((hmemL 0 v).mp (hv 0)).2.1
  have h1 : ∀ i, (G v).1 i = 0 := fun i => ((hmemL (i + 1) v).mp (hv (i + 1))).2.2 i (by omega)
  have hGz : G v = 0 := Prod.ext (funext h1) h2
  rw [hG, hv0, one_smul, sub_eq_zero] at hGz
  exact hGz

/-- **Step 2: `X / E` has countable dimension.** -/
theorem rank_quot_Ex_le {f : E_80 prm} (hb : Function.Bijective f) (S : Finset ℕ) :
    Module.rank (F_80 prm) (X_80 prm ⧸ Ex f S) ≤ Cardinal.aleph0 := by
  classical
  set M := imK f S
  let ι : X_80 prm →ₗ[F_80 prm] Z_80 prm ⧸ M := M.mkQ ∘ₗ LinearMap.inl _ _ _
  have hker : LinearMap.ker ι = Ex f S := by
    ext x; rw [LinearMap.mem_ker]; exact Submodule.Quotient.mk_eq_zero M
  let c : ℕ ⊕ ℕ → Z_80 prm ⧸ M := fun s => match s with
    | Sum.inl j => M.mkQ (f (Pi.single j 1, 0))
    | Sum.inr j => M.mkQ (f (0, Finsupp.single j 1))
  have hspan : Submodule.span (F_80 prm) (Set.range c) = ⊤ := by
    refine eq_top_iff.mpr fun q _ => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective M q
    obtain ⟨⟨w1, w2⟩, rfl⟩ := hb.2 z
    have hmem : ∀ s, c s ∈ Submodule.span (F_80 prm) (Set.range c) :=
      fun s => Submodule.subset_span ⟨s, rfl⟩
    -- the `Y` part
    have hY : ∀ y : Y_80 prm, M.mkQ (f (0, y)) ∈ Submodule.span (F_80 prm) (Set.range c) := by
      intro y
      induction y using Finsupp.induction_linear with
      | zero =>
        rw [show ((0 : X_80 prm), (0 : Y_80 prm)) = 0 from rfl, map_zero, map_zero]
        exact zero_mem _
      | add a b ha hb =>
        have e : ((0 : X_80 prm), a + b) = ((0 : X_80 prm), a) + (0, b) := by simp
        rw [e, map_add, map_add]; exact add_mem ha hb
      | single j t =>
        have e : ((0 : X_80 prm), Finsupp.single j t) = t • ((0 : X_80 prm), Finsupp.single j 1) :=
          Prod.ext (by simp) (by simp [Finsupp.smul_single])
        rw [e, map_smul, map_smul]; exact Submodule.smul_mem _ _ (hmem (Sum.inr j))
    -- the `X` part: off `S` it lands in `M`
    have hX : M.mkQ (f (w1, 0)) ∈ Submodule.span (F_80 prm) (Set.range c) := by
      have hk : w1 - ∑ k ∈ S, w1 k • (Pi.single k 1 : X_80 prm) ∈ Kx prm S :=
        mem_Kx.mpr (sub_finset_sum_apply prm w1 S)
      have hM : f (w1 - ∑ k ∈ S, w1 k • (Pi.single k 1 : X_80 prm), 0) ∈ M :=
        Submodule.mem_map_of_mem hk
      rw [apply_sub_sum prm f S w1] at hM
      have : M.mkQ (f (w1, 0)) = ∑ k ∈ S, w1 k • c (Sum.inl k) := by
        have h0 := (Submodule.Quotient.mk_eq_zero M).mpr hM
        rw [Submodule.Quotient.mk_sub, sub_eq_zero] at h0
        rw [Submodule.mkQ_apply, h0, ← Submodule.mkQ_apply, map_sum]
        simp [c]
      rw [this]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hmem (Sum.inl k))
    change M.mkQ (f (w1, w2)) ∈ _
    rw [apply_add_split prm f w1 w2, map_add]
    exact add_mem hX (hY w2)
  have h1 : Module.rank (F_80 prm) (X_80 prm ⧸ Ex f S)
      = Module.rank (F_80 prm) (LinearMap.range ι) := by
    rw [← hker]; exact (ι.quotKerEquivRange).rank_eq
  have h2 : Module.rank (F_80 prm) (LinearMap.range ι) ≤ Module.rank (F_80 prm) (Z_80 prm ⧸ M) :=
    Submodule.rank_le _
  have h3 : Module.rank (F_80 prm) (Z_80 prm ⧸ M) ≤ Cardinal.aleph0 := by
    rw [← rank_top, ← hspan]
    refine (rank_span_le _).trans ?_
    have hc : Cardinal.lift.{0} (Cardinal.mk (Set.range c))
        ≤ Cardinal.lift.{u} (Cardinal.mk (ℕ ⊕ ℕ)) := Cardinal.mk_range_le_lift
    rw [Cardinal.lift_uzero] at hc
    simpa using hc
  rw [h1]; exact h2.trans h3

/-- **Step 3**: `f(X_S × 0)` contains `X_N × 0` for some `N`. -/
theorem exists_van_subset_image {f : E_80 prm} (hf : f ∈ sub prm) (hb : Function.Bijective f)
    (S : Finset ℕ) : ∃ N, ∀ u : X_80 prm, (∀ j < N, u j = 0) →
      ∃ k, (∀ j ∈ S, k j = 0) ∧ f (k, 0) = (u, 0) := by
  obtain ⟨N, hN⟩ := SeqLC.exists_van_le_of_closed (Ex f S) (Ex_closed hf S)
    (rank_quot_Ex_le hb S)
  exact ⟨N, fun u hu => mem_Ex.mp (hN u hu)⟩

/-- **Open mapping for `B`**: the inverse of a bijective element of `B` lies in `B`. -/
theorem inv_mem_sub {f : E_80 prm} (hf : f ∈ sub prm) (hb : Function.Bijective f) :
    ((LinearEquiv.ofBijective f hb).symm : E_80 prm) ∈ sub prm := by
  classical
  set g : E_80 prm := ((LinearEquiv.ofBijective f hb).symm : E_80 prm) with hgdef
  have hfg : ∀ z, f (g z) = z := fun z => (LinearEquiv.ofBijective f hb).apply_symm_apply z
  have hgf : ∀ z, g (f z) = z := fun z => (LinearEquiv.ofBijective f hb).symm_apply_apply z
  -- `g (u, 0) = (k, 0)` with `k` vanishing on `S`, once `u` vanishes below `N`
  have key : ∀ S : Finset ℕ, ∃ N, ∀ u : X_80 prm, (∀ j < N, u j = 0) →
      (∀ j ∈ S, (g (u, 0)).1 j = 0) ∧ (g (u, 0)).2 = 0 := by
    intro S
    obtain ⟨N, hN⟩ := exists_van_subset_image hf hb S
    refine ⟨N, fun u hu => ?_⟩
    obtain ⟨k, hkS, hk⟩ := hN u hu
    have : g (u, 0) = (k, 0) := by rw [← hk, hgf]
    rw [this]
    exact ⟨hkS, rfl⟩
  obtain ⟨N0, hN0⟩ := key ∅
  have hS0 : ∀ u : X_80 prm, (∀ j ∈ Finset.range N0, u j = 0) → (g (u, 0)).2 = 0 :=
    fun u hu => (hN0 u fun j hj => hu j (Finset.mem_range.mpr hj)).2
  refine ⟨fun i => ?_, Finset.range N0,
    (Finset.range N0).biUnion fun j => (g (Pi.single j 1, 0)).2.support, hS0, fun u i hi => ?_⟩
  · obtain ⟨N, hN⟩ := key {i}
    exact ⟨Finset.range N, fun u hu =>
      (hN u fun j hj => hu j (Finset.mem_range.mpr hj)).1 i (Finset.mem_singleton_self i)⟩
  · rw [apply_snd_eq_sum_of_finEntries prm hS0 u i]
    refine Finset.sum_eq_zero fun j hj => ?_
    have : entryN prm g i j = 0 := by
      by_contra hne
      exact hi (Finset.mem_biUnion.mpr ⟨j, hj, Finsupp.mem_support_iff.mpr hne⟩)
    rw [this, mul_zero]

end R_80

end DartLean
