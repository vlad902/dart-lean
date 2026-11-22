module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Finsupp.PWO
public import Mathlib.Order.KonigLemma
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Monomial filtrations with a fixed Hilbert function

A *monomial filtration* of `k[σ]^ι` is the combinatorial shadow of a degree-compatible
filtration `W_d ⊆ (k[σ]_{≤ d})^ι` (its sets of leading position–monomial pairs,
`RaynaudGruson/LeadingTerms.lean`):
sets `L d ⊆ ι × ℕ^σ` of pairs of total degree `≤ d`, increasing in `d` and stable under
multiplication by each variable `x_j` (`d ↦ d + 1`). Homogenizing (`(i, α) ∈ L d` ↦
`(i, x₀^{d-|α|} x^α)`) these are exactly the monomial submodules of `k[x₀, σ]^ι`.

Exported:

* `MonomialFiltration σ ι`, `MonomialFiltration.GeneratedIn L e` (`L (d+1) = L d ∪ ⋃ⱼ xⱼ L d`
  for all `d ≥ e`).
* `MonomialFiltration.exists_generatedIn`: every monomial filtration is generated in some finite
  degree (Dickson's lemma: Mathlib `Finsupp.wellQuasiOrderedLE`).
* `MonomialFiltration.exists_forall_generatedIn`: **uniform bound.** For a fixed Hilbert function
  `g`, all monomial filtrations `L` with `|L d| = g d` are generated in degree `≤ e(g)`.

Proof of the uniform bound (replaces Macaulay's theorem, which would give the optimal `e`):
if `L` is generated in degree `≤ e` and `L'` has the same Hilbert function and agrees with `L`
up to degree `e`, then `L ⊆ L'` (induction on `d`) and hence `L = L'` (equal finite
cardinalities). So in the space of all such `L` (truncations `L|_{≤ d}` range over finite sets)
every point is isolated; Kőnig's lemma (Mathlib `exists_seq_forall_proj_of_forall_finite`)
applied to the tree of truncations of filtrations not generated in degree `≤ e`, for all `e`,
produces a limit filtration, which is generated in some degree `e₀` and agrees up to `e₀`
with a filtration not generated in degree `≤ e₀` — contradiction.
-/

namespace DartLean

variable {σ ι : Type*}

/-- Multiplication of a position–monomial pair by the variable `x_j`. -/
noncomputable def monoShift (j : σ) (p : ι × (σ →₀ ℕ)) : ι × (σ →₀ ℕ) :=
  (p.1, p.2 + Finsupp.single j 1)

/-- A monomial filtration of `k[σ]^ι` (see the module docstring). -/
structure MonomialFiltration (σ ι : Type*) where
  /-- The pairs (position, exponent) present in filtration degree `d`. -/
  set : ℕ → Set (ι × (σ →₀ ℕ))
  degree_le : ∀ d p, p ∈ set d → p.2.degree ≤ d
  mono : ∀ d, set d ⊆ set (d + 1)
  shift_mem : ∀ d j p, p ∈ set d → monoShift j p ∈ set (d + 1)

namespace MonomialFiltration

/-- `L` is generated in degrees `≤ e`: every pair of degree `d + 1 > e` comes from degree `d`. -/
def GeneratedIn (L : MonomialFiltration σ ι) (e : ℕ) : Prop :=
  ∀ d, e ≤ d → L.set (d + 1) ⊆ L.set d ∪ ⋃ j, monoShift j '' L.set d

variable (L : MonomialFiltration σ ι)

lemma finite_set [Finite σ] [Finite ι] (d : ℕ) : (L.set d).Finite :=
  ((Set.finite_univ (α := ι)).prod (Finsupp.finite_of_degree_le (σ := σ) d)).subset
    fun p hp => ⟨trivial, L.degree_le d p hp⟩

lemma GeneratedIn.mono {L : MonomialFiltration σ ι} {e e' : ℕ} (h : L.GeneratedIn e)
    (hee' : e ≤ e') : L.GeneratedIn e' :=
  fun d hd => h d (hee'.trans hd)

lemma mem_add_of_mem {i : ι} {α : σ →₀ ℕ} {D : ℕ} (h : (i, α) ∈ L.set D) (γ : σ →₀ ℕ) :
    (i, α + γ) ∈ L.set (D + γ.degree) := by
  induction γ using Finsupp.induction generalizing α D with
  | zero => simpa using h
  | single_add a b f _ _ ih =>
    have key : ∀ b : ℕ, ∀ D α, (i, α) ∈ L.set D → (i, α + Finsupp.single a b) ∈ L.set (D + b) := by
      intro b
      induction b with
      | zero => intro D α h; simpa using h
      | succ b ihb =>
        intro D α h
        have := L.shift_mem _ a _ (ihb D α h)
        simp only [monoShift, add_assoc, ← Finsupp.single_add] at this
        simpa [add_assoc] using this
    have h1 := key b D α h
    have h2 := ih h1
    rw [← add_assoc, map_add,
      Finsupp.degree_single, show D + (b + f.degree) = D + b + f.degree by omega]
    exact h2

lemma mem_of_le {i : ι} {c c' : ℕ} {α β : σ →₀ ℕ} (h : (i, α) ∈ L.set (c + α.degree))
    (hc : c ≤ c') (hαβ : α ≤ β) : (i, β) ∈ L.set (c' + β.degree) := by
  have h1 : ∀ k, (i, α) ∈ L.set (c + k + α.degree) := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have := L.mono _ ih
      rwa [show c + k + α.degree + 1 = c + (k + 1) + α.degree by omega] at this
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  have h2 := L.mem_add_of_mem (h1 k) (β - α)
  rwa [add_tsub_cancel_of_le hαβ, show c + k + α.degree + (β - α).degree = c + k + β.degree by
    rw [add_assoc, ← map_add, add_tsub_cancel_of_le hαβ]] at h2

/-- An element strictly above (in the homogenized order) a member is not a new generator. -/
lemma mem_union_of_lt {i : ι} {c c' d : ℕ} {α β : σ →₀ ℕ} (h : (i, α) ∈ L.set (c + α.degree))
    (hc : c ≤ c') (hαβ : α ≤ β) (hlt : c + α.degree < c' + β.degree)
    (hd : c' + β.degree = d + 1) :
    (i, β) ∈ L.set d ∪ ⋃ j, monoShift j '' L.set d := by
  classical
  by_cases hab : α = β
  · subst hab
    left
    have := L.mem_of_le h (c' := c' - 1) (by omega) le_rfl
    rwa [show c' - 1 + α.degree = d by omega] at this
  · right
    have hnle : ¬ β ≤ α := fun h' => hab (le_antisymm hαβ h')
    obtain ⟨j, hj⟩ : ∃ j, ¬ β j ≤ α j := by
      by_contra hcon
      push Not at hcon
      exact hnle fun x => hcon x
    have hsj : Finsupp.single j 1 ≤ β := fun x => by
      by_cases hx : x = j
      · subst hx; simp; omega
      · simp [Ne.symm hx]
    set β' := β - Finsupp.single j 1
    have hβ : β' + Finsupp.single j 1 = β := tsub_add_cancel_of_le hsj
    have hαβ' : α ≤ β' := fun x => by
      have := hαβ x
      by_cases hx : x = j
      · subst hx; simp [β']; omega
      · simp [β', Ne.symm hx, this]
    have hdeg : β'.degree + 1 = β.degree := by
      rw [← hβ, map_add, Finsupp.degree_single]
    refine Set.mem_iUnion.mpr ⟨j, (i, β'), ?_, ?_⟩
    · have := L.mem_of_le h hc hαβ'
      rwa [show c' + β'.degree = d by omega] at this
    · simp [monoShift, hβ]

/-- Every monomial filtration (`σ`, `ι` finite) is generated in some finite degree
(Dickson's lemma). -/
theorem exists_generatedIn [Finite σ] [Finite ι] (L : MonomialFiltration σ ι) :
    ∃ e, L.GeneratedIn e := by
  classical
  by_contra hne
  push Not at hne
  have hex : ∀ e, ∃ d, e ≤ d ∧ ∃ p ∈ L.set (d + 1), p ∉ L.set d ∪ ⋃ j, monoShift j '' L.set d := by
    intro e
    have := hne e
    simp only [GeneratedIn, not_forall, Set.not_subset] at this
    obtain ⟨d, hd, p, hp, hpn⟩ := this
    exact ⟨d, hd, p, hp, hpn⟩
  choose dd hdd pp hpp hppn using hex
  let seq : ℕ → ℕ := fun k => Nat.rec 0 (fun _ e => dd e + 1) k
  have hseq : ∀ k, seq (k + 1) = dd (seq k) + 1 := fun _ => rfl
  let D : ℕ → ℕ := fun k => dd (seq k) + 1
  have hD : StrictMono D := strictMono_nat_of_lt_succ fun k => by
    have := hdd (seq (k + 1))
    simp only [D, hseq] at this ⊢
    omega
  let q : ℕ → ι × (ℕ × (σ →₀ ℕ)) := fun k =>
    ((pp (seq k)).1, (D k - (pp (seq k)).2.degree, (pp (seq k)).2))
  have hwqo : WellQuasiOrdered (fun a b : ι × (ℕ × (σ →₀ ℕ)) => a.1 = b.1 ∧ a.2 ≤ b.2) :=
    (Finite.wellQuasiOrdered (· = ·)).prod wellQuasiOrdered_le
  obtain ⟨k, l, hkl, hpos, hle⟩ := hwqo q
  have hdegk := L.degree_le _ _ (hpp (seq k))
  have hdegl := L.degree_le _ _ (hpp (seq l))
  have hDkl := hD hkl
  obtain ⟨h1, h2⟩ := Prod.mk_le_mk.mp hle
  simp only [q] at hpos h1 h2
  apply hppn (seq l)
  have hk : ((pp (seq k)).1, (pp (seq k)).2) ∈
      L.set (D k - (pp (seq k)).2.degree + (pp (seq k)).2.degree) := by
    rw [Nat.sub_add_cancel hdegk]
    exact hpp (seq k)
  have := L.mem_union_of_lt hk h1 h2 (by simp only [D] at *; omega) (d := dd (seq l))
    (by simp only [D] at *; omega)
  rwa [hpos] at this

/-- If `L` is generated in degree `≤ e` and `L'` agrees with `L` up to degree `e`, then
`L ⊆ L'` in every degree. -/
lemma set_subset_of_agree {L L' : MonomialFiltration σ ι} {e : ℕ} (hgen : L.GeneratedIn e)
    (hagree : ∀ d ≤ e, L.set d = L'.set d) (d : ℕ) : L.set d ⊆ L'.set d := by
  induction d with
  | zero => exact (hagree 0 (Nat.zero_le _)).le
  | succ d ih =>
    by_cases hde : d + 1 ≤ e
    · exact (hagree _ hde).le
    · refine (hgen d (by omega)).trans (Set.union_subset ((ih.trans (L'.mono d))) ?_)
      refine Set.iUnion_subset fun j => ?_
      rintro _ ⟨p, hp, rfl⟩
      exact L'.shift_mem d j p (ih hp)

/-- **uniform generation degree.** For a fixed Hilbert function `g`, there is a
single `e` such that every monomial filtration with `|L d| = g d` for all `d` is generated in
degrees `≤ e`. (Field-free; replaces Macaulay's theorem in Stacks 053G for Prüfer bases.) -/
theorem exists_forall_generatedIn [Finite σ] [Finite ι] (g : ℕ → ℕ) :
    ∃ e, ∀ L : MonomialFiltration σ ι, (∀ d, (L.set d).ncard = g d) → L.GeneratedIn e := by
  classical
  by_contra hcon
  push Not at hcon
  let X := ι × (σ →₀ ℕ)
  let Good : (i : ℕ) → (Fin (i + 1) → Set X) → Prop := fun i t =>
    ∀ e, ∃ L : MonomialFiltration σ ι, (∀ d, (L.set d).ncard = g d) ∧ ¬ L.GeneratedIn e ∧
      ∀ d : Fin (i + 1), L.set d = t d
  let A : ℕ → Type _ := fun i => {t // Good i t}
  -- the possible truncations at level `i` form a finite set
  have hT : ∀ i, Set.Finite {t : Fin (i + 1) → Set X | ∀ d, t d ⊆ {p : X | p.2.degree ≤ i}} := by
    intro i
    have hS : Set.Finite {p : X | p.2.degree ≤ i} :=
      ((Set.finite_univ (α := ι)).prod (Finsupp.finite_of_degree_le (σ := σ) i)).subset
        fun p hp => ⟨trivial, hp⟩
    have := Set.Finite.pi (t := fun _ : Fin (i + 1) => {b | b ⊆ {p : X | p.2.degree ≤ i}})
      fun _ => hS.finite_subsets
    exact this.subset fun t ht => by simpa [Set.mem_pi] using ht
  have hmemT : ∀ i (L : MonomialFiltration σ ι),
      (fun d : Fin (i + 1) => L.set d) ∈
        {t : Fin (i + 1) → Set X | ∀ d, t d ⊆ {p : X | p.2.degree ≤ i}} := by
    intro i L d p hp
    exact (L.degree_le _ p hp).trans (by omega)
  have hfinA : ∀ i, Finite (A i) := by
    intro i
    refine Finite.of_injective (β := hT i |>.toFinset) (fun t => ⟨t.val, ?_⟩) ?_
    · obtain ⟨L, -, -, hL⟩ := t.property 0
      rw [Set.Finite.mem_toFinset]
      have := hmemT i L
      convert this using 1
      funext d; exact (hL d).symm
    · intro a b hab
      exact Subtype.ext (by simpa using congrArg Subtype.val hab)
  have hneA : ∀ i, Nonempty (A i) := by
    intro i
    by_contra hemp
    have hbad : ∀ t : Fin (i + 1) → Set X, ∃ e, ∀ L : MonomialFiltration σ ι,
        (∀ d, (L.set d).ncard = g d) → (∀ d : Fin (i + 1), L.set d = t d) → L.GeneratedIn e := by
      intro t
      by_contra h
      push Not at h
      exact hemp ⟨⟨t, fun e => by
        obtain ⟨L, h1, h2, h3⟩ := h e
        exact ⟨L, h1, h3, h2⟩⟩⟩
    choose et het using hbad
    set E := (hT i).toFinset.sup et
    obtain ⟨L, hL, hLn⟩ := hcon E
    apply hLn
    have hmem : (fun d : Fin (i + 1) => L.set d) ∈ (hT i).toFinset := by
      rw [Set.Finite.mem_toFinset]; exact hmemT i L
    exact (het _ L hL fun _ => rfl).mono (Finset.le_sup hmem)
  let π : {i j : ℕ} → i ≤ j → A j → A i := fun {i j} hij t =>
    ⟨fun d => t.val (Fin.castLE (by omega) d), fun e => by
      obtain ⟨L, h1, h2, h3⟩ := t.property e
      exact ⟨L, h1, h2, fun d => h3 (Fin.castLE _ d)⟩⟩
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (α := A) π
    (fun i a => by apply Subtype.ext; funext d; rfl)
    (fun i j k hij hjk a => by apply Subtype.ext; funext d; rfl)
    (fun i a => Set.toFinite _)
  set T : ℕ → Set X := fun d => (f d).val (Fin.last d)
  have hcompat : ∀ i (d : Fin (i + 1)), (f i).val d = T d := by
    intro i d
    have := congrArg (fun t : A d => t.val (Fin.last d)) (hf (i := d) (j := i) (by omega))
    simp only [π] at this
    change _ = (f (d : ℕ)).val (Fin.last d)
    rw [← this]
    congr 1
  have hgood : ∀ i e, ∃ L : MonomialFiltration σ ι, (∀ d, (L.set d).ncard = g d) ∧
      ¬ L.GeneratedIn e ∧ ∀ d ≤ i, L.set d = T d := by
    intro i e
    obtain ⟨L, h1, h2, h3⟩ := (f i).property e
    exact ⟨L, h1, h2, fun d hd => by
      have := h3 ⟨d, by omega⟩
      rw [this, hcompat]⟩
  let Linf : MonomialFiltration σ ι :=
    { set := T
      degree_le := fun d p hp => by
        obtain ⟨L, -, -, h⟩ := hgood d 0
        exact L.degree_le d p (by rwa [h d le_rfl])
      mono := fun d => by
        obtain ⟨L, -, -, h⟩ := hgood (d + 1) 0
        rw [← h d (by omega), ← h (d + 1) le_rfl]
        exact L.mono d
      shift_mem := fun d j p hp => by
        obtain ⟨L, -, -, h⟩ := hgood (d + 1) 0
        rw [← h (d + 1) le_rfl]
        exact L.shift_mem d j p (by rwa [h d (by omega)]) }
  have hHF : ∀ d, (Linf.set d).ncard = g d := by
    intro d
    obtain ⟨L, h1, -, h⟩ := hgood d 0
    change (T d).ncard = g d
    rw [← h d le_rfl, h1]
  obtain ⟨e₀, he₀⟩ := Linf.exists_generatedIn
  obtain ⟨L, h1, h2, h3⟩ := hgood e₀ e₀
  apply h2
  have hsub := set_subset_of_agree (L' := L) he₀ (fun d hd => (h3 d hd).symm)
  have heq : ∀ d, Linf.set d = L.set d := fun d =>
    Set.eq_of_subset_of_ncard_le (hsub d) (by rw [h1, hHF]) (L.finite_set d)
  intro d hd
  simp_rw [← heq]
  exact he₀ d hd

end MonomialFiltration

end DartLean
