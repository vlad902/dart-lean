module

public import DartLean.Slop.Completion.LinearCompact
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

universe u v w

namespace DartLean

/-! # Linear compactness: helpers for Noetherian arguments

* `isArtinian_of_smul_eq_zero`: a Noetherian module killed by a two-sided ideal `I` with `R ⧸ I`
  left Artinian is Artinian.
* `LCLimit.exists_solution_of_directed`: the **inverse-limit lemma** for linear compactness
  (D. Zelinsky, *Linearly compact modules and rings*, Amer. J. Math. **75** (1953) 79–90,
  Prop. 4, after Lefschetz, *Algebraic Topology*, II.27.6), in the form needed for a module `M`
  with a downward directed family of submodules `F t`: if every `M ⧸ F t` is linearly compact and
  `M` is complete for the family (every compatible family of residues `p t mod F t` has a common
  lift), then every finitely solvable system of congruences in `M` has a solution modulo every
  `N i ⊔ F t` simultaneously.

**Proof of the inverse-limit lemma.**  Call a family `S t ⊆ M` *admissible* if each `S t` is a
coset of a submodule containing `F t` and `S s ⊆ S t` whenever `F s ≤ F t`.  The solution sets
`Σ t` of the system modulo the `N i ⊔ F t` form an admissible family (linear compactness of
`M ⧸ F t`).  A chain of admissible families has an admissible intersection (linear compactness of
`M ⧸ F t` again), so Zorn gives a minimal admissible `m ≤ Σ`.  Minimality shows, by comparing `m`
with the admissible families `u ↦ ⋂_{w ∈ D, F w ≤ F u} (G w + F u)` (`shrink`), first that every
`m s` maps onto `m t` modulo `F t` when `F s ≤ F t`, and then that every `m t` is a single coset of
`F t`.  Points `p t ∈ m t` are then compatible, and their common lift solves everything. -/

/-- A Noetherian module killed by a two-sided ideal `I` with `R ⧸ I` left Artinian is Artinian. -/
theorem isArtinian_of_smul_eq_zero {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    [IsNoetherian R M] (I : Ideal R) [I.IsTwoSided] [IsArtinianRing (R ⧸ I)]
    (h : ∀ a ∈ I, ∀ m : M, a • m = 0) : IsArtinian R M := by
  have hT : Module.IsTorsionBySet R M (I : Set R) := fun m a => h a.val a.property m
  let _ := hT.module
  have : IsScalarTower R (R ⧸ I) M := hT.isScalarTower
  have : Module.Finite (R ⧸ I) M := Module.Finite.of_restrictScalars_finite R _ _
  have : IsArtinian (R ⧸ I) M := inferInstance
  -- An `R`-submodule is an `R ⧸ I`-submodule with the same carrier.
  let φ : Submodule R M → Submodule (R ⧸ I) M := fun N =>
    { carrier := N
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := by
        rintro ⟨r⟩ x hx
        exact N.smul_mem r hx }
  have hφ : StrictMono φ := fun a b hab => hab
  exact hφ.wellFoundedLT

namespace LCLimit

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- A finitely solvable system of congruences modulo submodules that all contain `F` is solvable
when `M ⧸ F` is linearly compact. -/
theorem solve_above {F : Submodule R M} (hlc : IsLinearlyCompact R (M ⧸ F)) {ι : Type*}
    (N : ι → Submodule R M) (c : ι → M) (hN : ∀ i, F ≤ N i)
    (hfin : ∀ s : Finset ι, ∃ x, ∀ i ∈ s, x - c i ∈ N i) : ∃ x, ∀ i, x - c i ∈ N i := by
  obtain ⟨y, hy⟩ := hlc.system (fun i => (N i).map F.mkQ) (fun i => F.mkQ (c i)) (fun s => by
      obtain ⟨x, hx⟩ := hfin s
      exact ⟨F.mkQ x, fun i hi => by
        rw [← map_sub]; exact Submodule.mem_map_of_mem (hx i hi)⟩)
  obtain ⟨x, rfl⟩ := F.mkQ_surjective y
  refine ⟨x, fun i => ?_⟩
  have h := hy i
  rw [← map_sub, ← Submodule.mem_comap, Submodule.comap_map_mkQ, sup_eq_right.mpr (hN i)] at h
  exact h

/-- `S` is a coset of a submodule containing `F`. -/
def IsCos (F : Submodule R M) (S : Set M) : Prop :=
  ∃ a : M, ∃ A : Submodule R M, F ≤ A ∧ S = {x | x - a ∈ A}

/-- The saturation `S + F`. -/
def sat (S : Set M) (F : Submodule R M) : Set M := {x | ∃ y ∈ S, x - y ∈ F}

theorem sat_mono {S S' : Set M} (h : S ⊆ S') (F : Submodule R M) : sat S F ⊆ sat S' F :=
  fun _ ⟨y, hy, hxy⟩ => ⟨y, h hy, hxy⟩

theorem isCos_solutions {F : Submodule R M} {ι : Type*} (K : ι → Submodule R M) (c : ι → M)
    (hF : ∀ i, F ≤ K i) (x : M) (hx : ∀ i, x - c i ∈ K i) :
    IsCos F {y | ∀ i, y - c i ∈ K i} := by
  refine ⟨x, ⨅ i, K i, le_iInf hF, Set.ext fun y => ?_⟩
  simp only [Set.mem_ofPred_eq, Submodule.mem_iInf]
  refine forall_congr' fun i => ⟨fun h => ?_, fun h => ?_⟩
  · have : y - x = (y - c i) - (x - c i) := by abel
    rw [this]; exact sub_mem h (hx i)
  · have : y - c i = (y - x) + (x - c i) := by abel
    rw [this]; exact add_mem h (hx i)

theorem IsCos.nonempty {F : Submodule R M} {S : Set M} (h : IsCos F S) : S.Nonempty := by
  obtain ⟨a, A, -, rfl⟩ := h
  exact ⟨a, by simp⟩

theorem IsCos.mem_of_sub_mem {F : Submodule R M} {S : Set M} (h : IsCos F S) {x y : M}
    (hy : y ∈ S) (hxy : x - y ∈ F) : x ∈ S := by
  obtain ⟨a, A, hFA, rfl⟩ := h
  have : x - a = (x - y) + (y - a) := by abel
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rw [this]; exact add_mem (hFA hxy) hy

theorem IsCos.sat_subset {F : Submodule R M} {S : Set M} (h : IsCos F S) : sat S F ⊆ S :=
  fun _ ⟨_, hy, hxy⟩ => h.mem_of_sub_mem hy hxy

theorem IsCos.mono {F F' : Submodule R M} {S : Set M} (h : IsCos F S) (hF : F' ≤ F) :
    IsCos F' S := by
  obtain ⟨a, A, hFA, rfl⟩ := h
  exact ⟨a, A, hF.trans hFA, rfl⟩

theorem IsCos.sat {F' : Submodule R M} {S : Set M} (h : IsCos F' S) (F : Submodule R M) :
    IsCos F (sat S F) := by
  obtain ⟨a, A, -, rfl⟩ := h
  refine ⟨a, A ⊔ F, le_sup_right, Set.ext fun x => ⟨?_, fun hx => ?_⟩⟩
  · rintro ⟨y, hy, hxy⟩
    have : x - a = (y - a) + (x - y) := by abel
    simp only [Set.mem_ofPred_eq] at hy ⊢
    rw [this]; exact Submodule.add_mem_sup hy hxy
  · obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hx
    refine ⟨a + p, by simpa using hp, ?_⟩
    have : x - (a + p) = q := by rw [← sub_sub, ← hpq]; abel
    rw [this]; exact hq

theorem IsCos.inter {F : Submodule R M} {S S' : Set M} (h : IsCos F S) (h' : IsCos F S')
    {z : M} (hz : z ∈ S) (hz' : z ∈ S') : IsCos F (S ∩ S') := by
  obtain ⟨a, A, hFA, rfl⟩ := h
  obtain ⟨b, B, hFB, rfl⟩ := h'
  have := isCos_solutions (F := F) (fun i : Bool => if i then A else B)
    (fun i => if i then a else b) (fun i => by cases i <;> simpa) z (fun i => by cases i <;> simpa)
  convert this using 1
  ext x
  simp [Bool.forall_bool, and_comm]

/-- A downward directed family of cosets of submodules containing `F` has a nonempty
intersection, again such a coset, when `M ⧸ F` is linearly compact. -/
theorem iInter_isCos {F : Submodule R M} (hlc : IsLinearlyCompact R (M ⧸ F)) {ι : Type*}
    (S : ι → Set M) (hS : ∀ i, IsCos F (S i)) (hdir : Directed (· ⊇ ·) S) :
    IsCos F (⋂ i, S i) := by
  choose a A hFA hSA using hS
  have hI : (⋂ i, S i) = {y | ∀ i, y - a i ∈ A i} := by
    ext y; simp [hSA]
  obtain ⟨x, hx⟩ := solve_above hlc A a hFA fun s => by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨0, fun i => (IsEmpty.false i).elim⟩
    · obtain ⟨z, hz⟩ := hdir.finset_le s
      refine ⟨a z, fun i hi => ?_⟩
      have : a z ∈ S i := hz i hi (by rw [hSA z]; simp)
      rwa [hSA i] at this
  rw [hI]
  exact isCos_solutions A a hFA x hx

/-- **The inverse-limit lemma for linear compactness** (Zelinsky 1953, Prop. 4).

Let `F t` be a downward directed family of submodules of `M` with every `M ⧸ F t` linearly
compact, and suppose `M` is complete for it: every family `p` with `p s - p t ∈ F t` whenever
`F s ≤ F t` has a common lift `x` (`x - p t ∈ F t` for all `t`).  Then every finitely solvable
system `x ≡ c i [mod N i]` has a solution modulo every `N i ⊔ F t` simultaneously. -/
theorem exists_solution_of_directed {T : Type w} (F : T → Submodule R M)
    (hdir : Directed (· ≥ ·) F) (hlc : ∀ t, IsLinearlyCompact R (M ⧸ F t))
    (hcomp : ∀ p : T → M, (∀ s t, F s ≤ F t → p s - p t ∈ F t) → ∃ x, ∀ t, x - p t ∈ F t)
    {ι : Type*} (N : ι → Submodule R M) (c : ι → M)
    (hfin : ∀ s : Finset ι, ∃ x, ∀ i ∈ s, x - c i ∈ N i) :
    ∃ x, ∀ t i, x - c i ∈ N i ⊔ F t := by
  classical
  set Adm : Set (T → Set M) :=
    {S | (∀ t, IsCos (F t) (S t)) ∧ ∀ s t, F s ≤ F t → S s ⊆ S t} with hAdm
  set Sig : T → Set M := fun t => {x | ∀ i, x - c i ∈ N i ⊔ F t} with hSig
  have hSigAdm : Sig ∈ Adm := by
    refine ⟨fun t => ?_, fun s t hst x hx i => sup_le_sup_left hst _ (hx i)⟩
    obtain ⟨x, hx⟩ := solve_above (hlc t) (fun i => N i ⊔ F t) c (fun _ => le_sup_right)
      fun s => let ⟨x, hx⟩ := hfin s; ⟨x, fun i hi => Submodule.mem_sup_left (hx i hi)⟩
    exact isCos_solutions (fun i => N i ⊔ F t) c (fun _ => le_sup_right) x hx
  obtain ⟨m, hmSig, hmin⟩ := zorn_le_nonempty₀ (α := (T → Set M)ᵒᵈ) Adm (fun C hCA hC y hy => by
    refine ⟨OrderDual.toDual fun t => ⋂ S : C, (OrderDual.ofDual (S : (T → Set M)ᵒᵈ)) t,
      ⟨fun t => ?_, fun s t hst => ?_⟩, fun z hz t => ?_⟩
    · refine iInter_isCos (hlc t) _ (fun S => (hCA S.property).1 t) fun S S' => ?_
      rcases hC.total S.property S'.property with h | h
      · exact ⟨S', h t, le_rfl⟩
      · exact ⟨S, le_rfl, h t⟩
    · exact Set.iInter_mono fun S => (hCA S.property).2 s t hst
    · exact Set.iInter_subset (fun S : C => (OrderDual.ofDual (S : (T → Set M)ᵒᵈ)) t) ⟨z, hz⟩)
    (OrderDual.toDual Sig) hSigAdm
  -- Unwrap the order dual.
  change T → Set M at m
  have hm : m ∈ Adm := hmin.prop
  have hmle : ∀ t, m t ⊆ Sig t := fun t => hmSig t
  have hminle : ∀ m' ∈ Adm, (∀ t, m' t ⊆ m t) → ∀ t, m t ⊆ m' t := fun m' hm' h =>
    @Maximal.le_of_ge _ _ _ (OrderDual.toDual m) (OrderDual.toDual m') hmin hm' h
  -- The shrinking construction.
  have shrink : ∀ (D : Set T) (G : T → Set M), (∀ w ∈ D, ∀ w', F w' ≤ F w → w' ∈ D) →
      (∀ u, ∃ w ∈ D, F w ≤ F u) → (∀ w ∈ D, G w ⊆ m w) → (∀ w ∈ D, IsCos (F w) (G w)) →
      (∀ w ∈ D, ∀ w' ∈ D, F w' ≤ F w → G w' ⊆ G w) →
      ∀ u, ∀ w ∈ D, F w ≤ F u → m u ⊆ sat (G w) (F u) := by
    intro D G hD hDne hGm hGcos hGmono u w hw hwu
    set m' : T → Set M := fun u => ⋂ w : {w // w ∈ D ∧ F w ≤ F u}, sat (G w) (F u) with hm'
    have hm'm : ∀ u, m' u ⊆ m u := by
      intro u x hx
      obtain ⟨w, hw, hwu⟩ := hDne u
      have h1 : x ∈ sat (G w) (F u) := Set.mem_iInter.mp hx ⟨w, hw, hwu⟩
      obtain ⟨y, hy, hxy⟩ := h1
      exact (hm.1 u).mem_of_sub_mem (hm.2 w u hwu (hGm w hw hy)) hxy
    have hm'A : m' ∈ Adm := by
      refine ⟨fun u => ?_, fun v u hvu x hx => ?_⟩
      · refine iInter_isCos (hlc u) _ (fun w => (hGcos w.val w.property.1).sat _) fun w₁ w₂ => ?_
        obtain ⟨w₃, h₁, h₂⟩ := hdir w₁.val w₂.val
        have hw₃ : w₃ ∈ D := hD w₁.val w₁.property.1 w₃ h₁
        exact ⟨⟨w₃, hw₃, h₁.trans w₁.property.2⟩, sat_mono (hGmono _ w₁.property.1 _ hw₃ h₁) _,
          sat_mono (hGmono _ w₂.property.1 _ hw₃ h₂) _⟩
      · refine Set.mem_iInter.mpr fun w => ?_
        obtain ⟨w', h₁, h₂⟩ := hdir w.val v
        have hw' : w' ∈ D := hD w.val w.property.1 w' h₁
        obtain ⟨y, hy, hxy⟩ := Set.mem_iInter.mp hx ⟨w', hw', h₂⟩
        exact ⟨y, hGmono _ w.property.1 _ hw' h₁ hy, hvu hxy⟩
    exact fun x hx => Set.mem_iInter.mp (hminle m' hm'A hm'm u hx) ⟨w, hw, hwu⟩
  -- Step 2: `m s` maps onto `m t` modulo `F t`.
  have surj : ∀ t s, F s ≤ F t → m t ⊆ sat (m s) (F t) := fun t s hst =>
    shrink Set.univ m (fun _ _ _ _ => trivial) (fun u => ⟨u, trivial, le_rfl⟩)
      (fun _ _ => le_rfl) (fun w _ => hm.1 w) (fun w _ w' _ h => hm.2 w' w h) t s trivial hst
  -- Step 3: every `m t` is a single coset of `F t`.
  have single : ∀ t, ∀ p ∈ m t, ∀ x ∈ m t, x - p ∈ F t := by
    intro t p hp
    have key := shrink {w | F w ≤ F t} (fun w => m w ∩ {x | x - p ∈ F t})
      (fun w hw w' h => h.trans hw)
      (fun u => let ⟨w, h₁, h₂⟩ := hdir u t; ⟨w, h₂, h₁⟩)
      (fun _ _ => Set.inter_subset_left)
      (fun w hw => by
        obtain ⟨y, hy, hpy⟩ := surj t w hw hp
        refine (hm.1 w).inter ⟨p, F t, hw, rfl⟩ hy ?_
        change y - p ∈ F t
        rw [← neg_sub]; exact neg_mem hpy)
      (fun w _ w' _ h => Set.inter_subset_inter_left _ (hm.2 w' w h)) t t (le_refl (F t)) le_rfl
    intro x hx
    obtain ⟨y, ⟨-, hyp⟩, hxy⟩ := key hx
    have : x - p = (x - y) + (y - p) := by abel
    rw [this]; exact add_mem hxy hyp
  choose p hp using fun t => (hm.1 t).nonempty
  obtain ⟨x, hx⟩ := hcomp p fun s t hst => single t (p t) (hp t) (p s) (hm.2 s t hst (hp s))
  exact ⟨x, fun t => hmle t ((hm.1 t).mem_of_sub_mem (hp t) (hx t))⟩

end LCLimit

end DartLean
