module

public import DartLean.Slop.Socle.LoewyJacobsonPower
public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingProperties.P_106.Def

@[expose] public section

/-! # Countable perfect rings with a dual or Ikeda–Nakayama condition are semiprimary

Engine of `T_101262` (countable ∧ local ∧ perfect (L) ∧ IN (R) ⟹ semiprimary) and `T_101263`
(countable ∧ perfect (L) ∧ dual (R) ⟹ semiprimary).  Everything is stated for **left** ideals of a
ring `A` (the theorems apply it to `A = Rᵐᵒᵖ`), with `J = J(A)` T-nilpotent for reverse-order
products (`RevTNil`, which is `P_82.right A`), so every nonzero left module has nonzero socle.
`S_γ = loewySeries A A γ` is the left Loewy series.

* `exists_jac_mul_mem`: for left ideals `Q ⊊ K` some `x ∈ K ∖ Q` has `J x ⊆ Q`.
* Loewy series: `mul_mem_loewySeries` (each `S_γ` is two-sided), `mem_loewySeries_add_one_iff`
  (`S_{γ+1} = {y | J y ⊆ S_γ}`), the shift lemma `mem_loewySeries_add_of_mul_mem`
  (`l(F) ⊆ S_c`, `y F ⊆ S_γ ⟹ y ∈ S_{c+γ}`), the height drop `mul_mem_loewySeries_of_add`
  (`S_β J = 0 ⟹ S_{β+δ} J ⊆ S_δ`), and the two finishing lemmas `isNilpotent_jacobson_of_one`,
  `isNilpotent_jacobson_of_add`.
* `exists_finset_lAnn_le` (**finite annihilator witnesses**): in a countable ring a left annihilator `Q`
  is `l(F)` for a finite `F ⊆ r(Q)`, given finitely many "types" of witnesses and a realisation
  of each left ideal maximal avoiding an element as a single left annihilator `l(b)`.
* Realisation: `real_of_dual` (from `P_91.left`) and `real_of_IN` (from `P_106.left`).
* `exists_types` (finitely many simple types), `mem_jacobson_of_rAnn_socle` (`r(S₁) ⊆ J`).
* Local rings: `socle_mul_jacobson` (`S₁ J = 0`), `lAnn_jacobson_le` (`l(J) ⊆ S_β`).
* Main results: `isSemiprimaryRing_of_dual`, `isSemiprimaryRing_of_local`.
-/

universe u

open MulOpposite

namespace DartLean

namespace CountablePerfect

variable {A : Type u} [Ring A]

local notation "J" => Ring.jacobson A

/-! ### Reverse-order T-nilpotence -/

/-- Reverse-order T-nilpotence of `J(A)`: for every sequence `g` in `J`, `gₙ ⋯ g₀ = 0` for some
`n`.  This is what `P_82.right A` (`= P_82 Aᵐᵒᵖ`) says about `A` itself. -/
def RevTNil (A : Type u) [Ring A] : Prop :=
  ∀ g : ℕ → A, (∀ i, g i ∈ Ring.jacobson A) →
    ∃ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => g i)).reverse.prod = 0

theorem revTNil_of_P_82_right (h : P_82.right A) : RevTNil A := by
  obtain ⟨_, hTop⟩ := h
  intro g hg
  obtain ⟨n, hn⟩ := hTop (fun i => op (g i))
    (fun i => TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (hg i))
  refine ⟨n, ?_⟩
  have hmap : (List.ofFn fun i : Fin (n + 1) => op (g i))
      = (List.ofFn fun i : Fin (n + 1) => g i).map op := by
    rw [List.map_ofFn]; rfl
  have key : ((List.ofFn fun i : Fin (n + 1) => g i).map op).prod
      = op ((List.ofFn fun i : Fin (n + 1) => g i).reverse.prod) := by
    rw [MulOpposite.op_list_prod, List.map_reverse, List.reverse_reverse]
  rw [hmap, key] at hn
  exact op_eq_zero_iff _ |>.mp hn

theorem isArtinianRing_of_P_82_right (h : P_82.right A) : IsArtinianRing (A ⧸ J) :=
  (P_24.symmetric_iff A).mpr h.1

theorem isSemisimpleRing_of_P_82_right (h : P_82.right A) : IsSemisimpleRing (A ⧸ J) :=
  have := isArtinianRing_of_P_82_right h
  IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson A)

theorem reverse_prod_ofFn_succ (f : ℕ → A) (m : ℕ) :
    (List.ofFn (fun i : Fin (m + 2) => f i)).reverse.prod =
      f (m + 1) * (List.ofFn (fun i : Fin (m + 1) => f i)).reverse.prod := by
  rw [List.ofFn_succ_last, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.prod_cons]
  simp only [Fin.val_last, Fin.val_castSucc]

/-- Every element of `J` is nilpotent. -/
theorem exists_pow_eq_zero (hT : RevTNil A) {j : A} (hj : j ∈ J) : ∃ n : ℕ, j ^ n = 0 := by
  obtain ⟨n, hn⟩ := hT (fun _ => j) (fun _ => hj)
  exact ⟨n + 1, by
    rw [pow_succ]; simpa [List.ofFn_const, List.reverse_replicate, List.prod_replicate] using hn⟩

/-- **Left semi-Artinian, relative form.**  If `x₀ ∈ K ∖ Q` (left ideals), some `x ∈ K ∖ Q` has
`J x ⊆ Q`: otherwise `x_{k+1} = g_k x_k` stays in `K ∖ Q`, while `x_{n+1} = gₙ ⋯ g₀ x₀ = 0`. -/
theorem exists_jac_mul_mem (hT : RevTNil A) {Q K : Ideal A} {x₀ : A} (hx₀K : x₀ ∈ K)
    (hx₀Q : x₀ ∉ Q) : ∃ x ∈ K, x ∉ Q ∧ ∀ j ∈ J, j * x ∈ Q := by
  by_contra hcon
  push Not at hcon
  choose! g hgJ hgN using hcon
  let x : ℕ → A := fun n => Nat.rec x₀ (fun _ p => g p * p) n
  have hxs : ∀ k, x (k + 1) = g (x k) * x k := fun _ => rfl
  have hx : ∀ k, x k ∈ K ∧ x k ∉ Q := by
    intro k
    induction k with
    | zero => exact ⟨hx₀K, hx₀Q⟩
    | succ k ih => rw [hxs]; exact ⟨K.smul_mem _ ih.1, hgN _ ih.1 ih.2⟩
  obtain ⟨n, hn⟩ := hT (fun k => g (x k)) (fun k => hgJ _ (hx k).1 (hx k).2)
  have hprod : ∀ m : ℕ,
      x (m + 1) = (List.ofFn (fun i : Fin (m + 1) => g (x i))).reverse.prod * x₀ := by
    intro m
    induction m with
    | zero => simp [x]
    | succ m ih =>
      rw [hxs (m + 1), List.ofFn_succ_last, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.prod_cons, mul_assoc]
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [← ih]
  exact (hx (n + 1)).2 (by rw [hprod n, hn, zero_mul]; exact Q.zero_mem)


/-! ### The Loewy series of `_A A` -/

theorem mem_loewySeries_limit {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) {x : A} :
    x ∈ loewySeries A A α ↔ ∃ β < α, x ∈ loewySeries A A β := by
  rw [loewySeries_limit hα]
  constructor
  · intro hx
    have : Nonempty (Set.Iio α) := ⟨⟨0, hα.bot_lt⟩⟩
    have hdir : Directed (· ≤ ·) (fun β : Set.Iio α => loewySeries A A β.val) :=
      (monotone_loewySeries.comp (Subtype.mono_coe _)).directed_le
    obtain ⟨β, hβ⟩ := (Submodule.mem_iSup_of_directed _ hdir).1 hx
    exact ⟨β.val, β.property, hβ⟩
  · rintro ⟨β, hβ, hx⟩
    exact Submodule.mem_iSup_of_mem (⟨β, hβ⟩ : Set.Iio α) hx

/-- The right annihilator of a Loewy term, a (two-sided, in particular left) ideal. -/
def rAnnLoewy (γ : Ordinal.{u}) : Ideal A where
  carrier := {z | ∀ x ∈ loewySeries A A γ, x * z = 0}
  zero_mem' x _ := mul_zero x
  add_mem' ha hb x hx := by rw [mul_add, ha x hx, hb x hx, add_zero]
  smul_mem' r z hz x hx := by
    rw [smul_eq_mul, ← mul_assoc]
    exact hz _ (mul_mem_loewySeries hx r)

section Semilocal

variable [IsSemisimpleRing (A ⧸ Ring.jacobson A)]

theorem mem_loewySeries_add_one_iff (α : Ordinal.{u}) {x : A} :
    x ∈ loewySeries A A (α + 1) ↔ ∀ j ∈ J, j * x ∈ loewySeries A A α := by
  rw [loewySeries_add_one, mem_socleSucc, socle_eq_jacobsonTorsion]
  change (∀ j ∈ Ring.jacobson A, j • Submodule.Quotient.mk x = 0) ↔ _
  simp only [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]

theorem mem_loewySeries_one_iff {x : A} :
    x ∈ loewySeries A A 1 ↔ ∀ j ∈ J, j * x = 0 := by
  rw [← zero_add (1 : Ordinal.{u}), mem_loewySeries_add_one_iff, loewySeries_zero]
  simp only [Submodule.mem_bot]

/-- **Shift lemma.**  If `l(F) ⊆ S_c` for a finite `F`, then `y F ⊆ S_γ` forces `y ∈ S_{c+γ}`. -/
theorem mem_loewySeries_add_of_mul_mem (F : Finset A) {c : Ordinal.{u}}
    (hF : ∀ y : A, (∀ f ∈ F, y * f = 0) → y ∈ loewySeries A A c) (γ : Ordinal.{u}) :
    ∀ y : A, (∀ f ∈ F, y * f ∈ loewySeries A A γ) → y ∈ loewySeries A A (c + γ) := by
  induction γ using Ordinal.limitRecOn with
  | zero =>
    intro y hy
    rw [add_zero]
    exact hF y fun f hf => by simpa using hy f hf
  | add_one γ ih =>
    intro y hy
    rw [← add_assoc, mem_loewySeries_add_one_iff]
    intro j hj
    apply ih
    intro f hf
    rw [mul_assoc]
    exact (mem_loewySeries_add_one_iff γ).1 (hy f hf) j hj
  | limit γ hγ ih =>
    intro y hy
    have : ∀ f ∈ F, ∃ β < γ, y * f ∈ loewySeries A A β := fun f hf =>
      (mem_loewySeries_limit hγ).1 (hy f hf)
    choose! β hβγ hβ using this
    have hb : F.sup β < γ := (Finset.sup_lt_iff hγ.bot_lt).2 hβγ
    exact loewySeries_mono (add_le_add_right hb.le c)
      (ih _ hb y fun f hf => loewySeries_mono (Finset.le_sup hf) (hβ f hf))

/-- **Height drop**: if `S_β J = 0` then `S_{β+δ} J ⊆ S_δ`. -/
theorem mul_mem_loewySeries_of_add {β : Ordinal.{u}}
    (hβ : ∀ x ∈ loewySeries A A β, ∀ j ∈ J, x * j = 0) (δ : Ordinal.{u}) :
    ∀ x ∈ loewySeries A A (β + δ), ∀ j ∈ J, x * j ∈ loewySeries A A δ := by
  induction δ using Ordinal.limitRecOn with
  | zero =>
    intro x hx j hj
    rw [add_zero] at hx
    rw [hβ x hx j hj]
    exact zero_mem _
  | add_one δ ih =>
    intro x hx j hj
    rw [← add_assoc, mem_loewySeries_add_one_iff] at hx
    rw [mem_loewySeries_add_one_iff]
    intro a ha
    rw [← mul_assoc]
    exact ih _ (hx a ha) j hj
  | limit δ hδ ih =>
    intro x hx j hj
    obtain ⟨γ, hγ, hxγ⟩ := (mem_loewySeries_limit (Ordinal.isSuccLimit_add β hδ)).1 hx
    obtain ⟨δ', hδ', hγδ'⟩ := (Ordinal.lt_add_iff_of_isSuccLimit hδ).1 hγ
    exact loewySeries_mono hδ'.le (ih δ' hδ' x (loewySeries_mono hγδ'.le hxγ) j hj)

/-- In a nontrivial ring whose left modules are semi-Artinian the Loewy series of `_A A` reaches
`A` at a successor `λ + 1` with `S_λ ≠ A`; then `J ⊆ S_λ`. -/
theorem exists_top (hT : RevTNil A) [Nontrivial A] :
    ∃ l : Ordinal.{u}, loewySeries A A (l + 1) = ⊤ ∧ loewySeries A A l ≠ ⊤ := by
  have hsa : ∀ N : Ideal A, N ≠ ⊤ → TauCeti.socle A (A ⧸ N) ≠ ⊥ := by
    intro N hN
    have h1 : (1 : A) ∉ N := fun h => hN ((Ideal.eq_top_iff_one N).mpr h)
    obtain ⟨x, -, hxN, hxJ⟩ := exists_jac_mul_mem hT (K := ⊤) Submodule.mem_top h1
    rw [Submodule.ne_bot_iff]
    refine ⟨Submodule.Quotient.mk x, ?_, ?_⟩
    · rw [socle_eq_jacobsonTorsion]
      intro j hj
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
      exact hxJ j hj
    · rwa [Ne, Submodule.Quotient.mk_eq_zero]
  obtain ⟨α, hα⟩ := loewyLength_ne_top_iff_exists.1 (loewyLength_ne_top_iff.2 hsa)
  set ν := sInf {α : Ordinal.{u} | loewySeries A A α = ⊤} with hν
  have hνmem : loewySeries A A ν = ⊤ := csInf_mem (s := {α | loewySeries A A α = ⊤}) ⟨α, hα⟩
  have hlt : ∀ β < ν, loewySeries A A β ≠ ⊤ := fun β hβ h =>
    (notMem_of_lt_csInf hβ (OrderBot.bddBelow _)) h
  rcases Ordinal.zero_or_succ_or_isSuccLimit ν with h0 | ⟨l, hl⟩ | hlim
  · rw [h0, loewySeries_zero] at hνmem
    exact absurd hνmem bot_ne_top
  · refine ⟨l, ?_, hlt l ?_⟩
    · rw [← Order.succ_eq_add_one, hl]; exact hνmem
    · rw [← hl]; exact Order.lt_succ l
  · have h1 : (1 : A) ∈ loewySeries A A ν := hνmem ▸ Submodule.mem_top
    obtain ⟨β, hβ, h1β⟩ := (mem_loewySeries_limit hlim).1 h1
    exact absurd ((Ideal.eq_top_iff_one _).mpr h1β) (hlt β hβ)

theorem jacobson_le_loewySeries {l : Ordinal.{u}} (hl : loewySeries A A (l + 1) = ⊤) :
    J ≤ loewySeries A A l := fun j hj => by
  have h1 : (1 : A) ∈ loewySeries A A (l + 1) := hl ▸ Submodule.mem_top
  simpa using (mem_loewySeries_add_one_iff l).1 h1 j hj

/-- **Finishing, `c = 1`.**  A finite `F ⊆ J` with `l(F) ⊆ Soc(_A A)` makes `J` nilpotent. -/
theorem isNilpotent_jacobson_of_one (hT : RevTNil A) [Nontrivial A] (F : Finset A)
    (hFJ : ∀ f ∈ F, f ∈ J) (hF : ∀ y : A, (∀ f ∈ F, y * f = 0) → y ∈ loewySeries A A 1) :
    IsNilpotent J := by
  obtain ⟨l, hl, hlne⟩ := exists_top hT
  have hJ := jacobson_le_loewySeries hl
  have h1 : (1 : A) ∈ loewySeries A A (1 + l) :=
    mem_loewySeries_add_of_mul_mem F hF l 1 fun f hf => by rw [one_mul]; exact hJ (hFJ f hf)
  by_cases hω : Ordinal.omega0 ≤ l
  · rw [Ordinal.one_add_of_omega0_le hω] at h1
    exact absurd ((Ideal.eq_top_iff_one _).mpr h1) hlne
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 (not_le.1 hω)
    refine ⟨n + 1, ?_⟩
    rw [Submodule.pow_succ, Submodule.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha j hj
    exact (Submodule.mem_bot A).2 ((mem_loewySeries_nat_iff n).1 (hJ hj) a ha)

/-- **Finishing, general `β`**: if `S_β J = 0` and a
finite `F ⊆ J` has `l(F) ⊆ S_β`, then `J` is nilpotent. -/
theorem isNilpotent_jacobson_of_add (hT : RevTNil A) [Nontrivial A] (F : Finset A)
    (hFJ : ∀ f ∈ F, f ∈ J) {β : Ordinal.{u}}
    (hβ : ∀ x ∈ loewySeries A A β, ∀ j ∈ J, x * j = 0)
    (hF : ∀ y : A, (∀ f ∈ F, y * f = 0) → y ∈ loewySeries A A β) :
    IsNilpotent J := by
  obtain ⟨l, hl, hlne⟩ := exists_top hT
  have hJ := jacobson_le_loewySeries hl
  have h1 : (1 : A) ∈ loewySeries A A (β + l) :=
    mem_loewySeries_add_of_mul_mem F hF l 1 fun f hf => by rw [one_mul]; exact hJ (hFJ f hf)
  have hlt : l < β * Ordinal.omega0 := by
    by_contra h
    have := (Ordinal.add_le_right_iff_mul_omega0_le).2 (not_lt.1 h)
    exact hlne ((Ideal.eq_top_iff_one _).mpr (loewySeries_mono this h1))
  obtain ⟨c, hc, hlc⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0).1 hlt
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hc
  have key : ∀ k : ℕ, J ^ k ≤ rAnnLoewy (β * k) := by
    intro k
    induction k with
    | zero =>
      intro z _ x hx
      rw [Nat.cast_zero, mul_zero, loewySeries_zero, Submodule.mem_bot] at hx
      rw [hx, zero_mul]
    | succ k ih =>
      rw [Ideal.IsTwoSided.pow_succ, Ideal.mul_le]
      intro a ha z hz x hx
      have hx' : x ∈ loewySeries A A (β + β * k) := by
        rwa [show k + 1 = 1 + k from Nat.add_comm k 1, Nat.cast_add, Nat.cast_one,
          mul_add, mul_one] at hx
      rw [← mul_assoc]
      exact ih hz _ (mul_mem_loewySeries_of_add hβ _ x hx' a ha)
  refine ⟨n + 1, ?_⟩
  rw [Ideal.IsTwoSided.pow_succ, Submodule.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
  intro j hj z hz
  exact (Submodule.mem_bot A).2 (key n hz j (loewySeries_mono hlc.le (hJ hj)))

end Semilocal


/-! ### Annihilators, colon ideals, and maximal ideals avoiding an element -/

/-- The left annihilator of a set, as a left ideal. -/
def lAnn (s : Set A) : Ideal A where
  carrier := {x | ∀ c ∈ s, x * c = 0}
  zero_mem' c _ := zero_mul c
  add_mem' ha hb c hc := by rw [add_mul, ha c hc, hb c hc, add_zero]
  smul_mem' r x hx c hc := by rw [smul_eq_mul, mul_assoc, hx c hc, mul_zero]

theorem mem_lAnn {s : Set A} {x : A} : x ∈ lAnn s ↔ ∀ c ∈ s, x * c = 0 := Iff.rfl

/-- The right annihilator of a set. -/
def rAnn (s : Set A) : Set A := {y | ∀ b ∈ s, b * y = 0}

theorem mem_rAnn {s : Set A} {y : A} : y ∈ rAnn s ↔ ∀ b ∈ s, b * y = 0 := Iff.rfl

/-- The colon left ideal `(Q : w) = {r | r w ∈ Q}`. -/
def colon (Q : Ideal A) (w : A) : Ideal A where
  carrier := {r | r * w ∈ Q}
  zero_mem' := by simp
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq, add_mul] at *; exact Q.add_mem ha hb
  smul_mem' c r hr := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_assoc] at *; exact Q.mul_mem_left c hr

theorem mem_colon {Q : Ideal A} {w r : A} : r ∈ colon Q w ↔ r * w ∈ Q := Iff.rfl

/-- A left ideal maximal among those avoiding `v`. -/
theorem exists_maximal_avoid {H₀ : Ideal A} {v : A} (hv : v ∉ H₀) :
    ∃ H : Ideal A, H₀ ≤ H ∧ v ∉ H ∧ ∀ L : Ideal A, H < L → v ∈ L := by
  obtain ⟨H, hH₀, hHs, hmax⟩ := zorn_le_nonempty₀ {L : Ideal A | H₀ ≤ L ∧ v ∉ L}
    (fun c hcs hc y hy => by
      refine ⟨sSup c, ⟨(hcs hy).1.trans (le_sSup hy), fun hv' => ?_⟩, fun z hz => le_sSup hz⟩
      obtain ⟨L, hL, hvL⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hc.directedOn).1 hv'
      exact (hcs hL).2 hvL) H₀ ⟨le_rfl, hv⟩
  refine ⟨H, hH₀, hHs.2, fun L hHL => ?_⟩
  by_contra hvL
  exact hHL.not_ge (hmax ⟨hH₀.trans hHL.le, hvL⟩ hHL.le)

/-- If `H c = 0` and `v c ≠ 0` for an `H` maximal avoiding `v`, then `l(c) = H`. -/
theorem lAnn_eq_of_maximal {H : Ideal A} {v c : A} (hHc : ∀ x ∈ H, x * c = 0) (hvc : v * c ≠ 0)
    (hmax : ∀ L : Ideal A, H < L → v ∈ L) : ∀ x, x * c = 0 ↔ x ∈ H := by
  intro x
  refine ⟨fun hx => ?_, hHc x⟩
  by_contra hxH
  have hlt : H < lAnn {c} :=
    lt_of_le_of_ne (fun y hy => by simpa [mem_lAnn] using hHc y hy)
      (fun h => hxH (h ▸ (by simpa [mem_lAnn] using hx)))
  exact hvc (by simpa [mem_lAnn] using hmax _ hlt)

/-- **Realisation from duality**: if `B = l(r(B))` for every left ideal, every `H` maximal avoiding
`v` is `l(b)` for one `b`. -/
theorem real_of_dual (hD : P_91.left A) {H : Ideal A} {v : A} (hvH : v ∉ H)
    (hmax : ∀ L : Ideal A, H < L → v ∈ L) : ∃ b : A, ∀ x, x * b = 0 ↔ x ∈ H := by
  have h := hD H
  have hv : v ∉ {x : A | ∀ y : A, (∀ b ∈ H, b * y = 0) → x * y = 0} := by
    rw [h]; exact hvH
  simp only [Set.mem_ofPred_eq, not_forall] at hv
  obtain ⟨y, hy, hvy⟩ := hv
  exact ⟨y, lAnn_eq_of_maximal hy hvy hmax⟩

/-- **Realisation from the Ikeda–Nakayama condition** (valid without locality): let `H ⊇ Q` be maximal avoiding `v`, where `(Q : v) = M` is a maximal left
ideal and `b₀ ∈ r(Q)` has `v b₀ ≠ 0`.  Then `A' := Q + A v` meets `H` in `Q`, so IN splits
`b₀ = b₁ + b₂` with `b₁ ∈ r(A')`, `b₂ ∈ r(H)`; and `v b₂ = v b₀ ≠ 0` forces `l(b₂) = H`. -/
theorem real_of_IN (hIN : P_106.left A) {Q M H : Ideal A} {v b₀ : A} (hM : IsCoatom M)
    (hvM : colon Q v = M) (hQH : Q ≤ H) (hvH : v ∉ H) (hmax : ∀ L : Ideal A, H < L → v ∈ L)
    (hb₀ : b₀ ∈ rAnn (Q : Set A)) (hvb₀ : v * b₀ ≠ 0) :
    ∃ b : A, ∀ x, x * b = 0 ↔ x ∈ H := by
  set A' : Ideal A := Q ⊔ Submodule.span A {v}
  have hmeet : ∀ x ∈ A' ⊓ H, x ∈ Q := by
    intro x hx
    obtain ⟨hxA, hxH⟩ := Submodule.mem_inf.1 hx
    obtain ⟨q, hq, y, hy, rfl⟩ := Submodule.mem_sup.1 hxA
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
    by_cases hs : s ∈ M
    · rw [← hvM, mem_colon] at hs
      exact Q.add_mem hq hs
    · exfalso
      have hlt : M < M ⊔ Submodule.span A {s} :=
        lt_of_le_of_ne le_sup_left fun h =>
          hs (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self s))
      have h1 : (1 : A) ∈ M ⊔ Submodule.span A {s} := (hM.2 _ hlt) ▸ Submodule.mem_top
      obtain ⟨m, hm, y, hy, hmy⟩ := Submodule.mem_sup.1 h1
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
      apply hvH
      have hsv : s • v ∈ H := by
        have := H.sub_mem hxH (hQH hq)
        simpa using this
      have hmv : m * v ∈ H := hQH (by rw [← hvM, mem_colon] at hm; exact hm)
      have : v = m * v + t • (s • v) := by
        rw [smul_eq_mul] at hmy
        rw [smul_smul, smul_eq_mul, ← add_mul, hmy, one_mul]
      rw [this]
      exact H.add_mem hmv (H.smul_mem t hsv)
  obtain ⟨b₁, b₂, hb₁, hb₂, hsum⟩ :=
    (hIN A' H b₀).1 fun x hx => hb₀ x (hmeet x hx)
  have hvA : v ∈ A' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
  have hvb₂ : v * b₂ ≠ 0 := by
    rwa [hsum, mul_add, hb₁ v hvA, zero_add] at hvb₀
  exact ⟨b₂, lAnn_eq_of_maximal hb₂ hvb₂ hmax⟩


/-! ### Finitely many annihilator witnesses (countable case) -/

/-- **Finite annihilator witnesses, countable case** (stated abstractly).  Let `A` be countable and `Q = l(r(Q))` a left annihilator.  Assume
* (*witnesses*) every left ideal `K ⊋ Q` contains `w` whose colon `(Q : w)` is one of finitely many
  maximal left ideals `M ∈ T`;
* (*realisation*) every left ideal `H ⊇ Q` maximal among those avoiding some `v` with `(Q : v)`
  maximal is `l(b)` for a single `b`.

Then `Q = l(F)` for a finite `F ⊆ r(Q)`.

*Proof.* Enumerate `r(Q) = {c₀, c₁, …}` and put `Kₘ = l(c₀, …, cₘ)`, a decreasing chain with
intersection `l(r(Q)) = Q`; suppose every `Kₘ ⊋ Q`.  By pigeonhole one `M ∈ T` has witnesses in
every `Kₘ`.  In `A ⧸ Q` pick inductively `wₙ ∈ K_n` with `(Q : wₙ) = M` and `A w̄ₙ` independent of
`A w̄₀ + ⋯ + A w̄ₙ₋₁` (that sum has finite length, so it meets some `K̄ₘ` in `0`).  With
`H₀ = Q + Σ A (w₀ - wₖ)`, the element `v = w₀` lies in every `Kₘ + H₀` but not in `H₀` (a relation
would give coefficients in `M` summing to `1`).  Extend `H₀` to `H` maximal avoiding `v` and
realise `H = l(b)`.  Then `b ∈ r(Q)`, so `b = c_k` and `K_k ⊆ H`, whence `v ∈ H`: contradiction. -/
theorem exists_finset_lAnn_le [Countable A] (Q : Ideal A) (T : Finset (Ideal A))
    (hQ : ∀ x, (∀ y ∈ rAnn (Q : Set A), x * y = 0) → x ∈ Q)
    (hwit : ∀ K : Ideal A, Q < K → ∃ M ∈ T, IsCoatom M ∧ ∃ w ∈ K, colon Q w = M)
    (hreal : ∀ (M H : Ideal A) (v : A), IsCoatom M → colon Q v = M → Q ≤ H → v ∉ H →
      (∀ L : Ideal A, H < L → v ∈ L) → ∃ b : A, ∀ x, x * b = 0 ↔ x ∈ H) :
    ∃ F : Finset A, (∀ c ∈ F, c ∈ rAnn (Q : Set A)) ∧ ∀ y, (∀ c ∈ F, y * c = 0) → y ∈ Q := by
  classical
  obtain ⟨c, hc⟩ := (Set.to_countable (rAnn (Q : Set A))).exists_eq_range
    ⟨0, fun b _ => mul_zero b⟩
  have hcQ : ∀ k, c k ∈ rAnn (Q : Set A) := fun k => hc ▸ Set.mem_range_self k
  set Fm : ℕ → Finset A := fun m => (Finset.range (m + 1)).image c with hFm
  set K : ℕ → Ideal A := fun m => lAnn (Fm m : Set A) with hK
  have hFmQ : ∀ m, ∀ d ∈ Fm m, d ∈ rAnn (Q : Set A) := by
    intro m d hd
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hd
    exact hcQ k
  have hmemK : ∀ {x m}, x ∈ K m ↔ ∀ k ≤ m, x * c k = 0 := by
    intro x m
    simp only [hK, mem_lAnn, hFm, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨fun h k hk => h k (by omega), fun h k hk => h k (by omega)⟩
  have hKanti : Antitone K := fun m m' hmm' x hx =>
    hmemK.2 fun k hk => hmemK.1 hx k (hk.trans hmm')
  have hQK : ∀ m, Q ≤ K m := fun m x hx => hmemK.2 fun k _ => hcQ k x hx
  have hKinf : ∀ x, (∀ m, x ∈ K m) → x ∈ Q := fun x hx => hQ x fun y hy => by
    rw [hc] at hy
    obtain ⟨k, rfl⟩ := hy
    exact hmemK.1 (hx k) k le_rfl
  by_contra hne
  push Not at hne
  have hQltK : ∀ m, Q < K m := fun m => by
    obtain ⟨y, hy, hyQ⟩ := hne (Fm m) (hFmQ m)
    refine lt_of_le_of_ne (hQK m) fun h => hyQ ?_
    rw [h]
    exact mem_lAnn.2 fun d hd => hy d hd
  -- pigeonhole: one type `M` occurs in every `K m`
  have hpig : ∃ M ∈ T, IsCoatom M ∧ ∀ m, ∃ w ∈ K m, colon Q w = M := by
    by_contra hcon
    push Not at hcon
    choose! mM hmM using hcon
    obtain ⟨M, hMT, hM, w, hw, hwM⟩ := hwit _ (hQltK (T.sup mM))
    exact hmM M hMT hM w (hKanti (Finset.le_sup hMT) hw) hwM
  obtain ⟨M, -, hM, hgood⟩ := hpig
  set π : A →ₗ[A] A ⧸ Q := Q.mkQ with hπ
  have hπQ : ∀ x, π x = 0 ↔ x ∈ Q := fun x => Submodule.Quotient.mk_eq_zero Q
  have hart : ∀ w, colon Q w = M → IsArtinian A (Submodule.span A {π w}) := by
    intro w hw
    have hker : LinearMap.ker (LinearMap.toSpanSingleton A (A ⧸ Q) (π w)) = M := by
      ext r
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← map_smul, smul_eq_mul, hπQ,
        ← mem_colon, hw]
    have : IsSimpleModule A (A ⧸ M) := isSimpleModule_iff_isCoatom.2 hM
    have e := (Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearMap.toSpanSingleton A (A ⧸ Q) (π w)).quotKerEquivRange
    rw [← LinearMap.span_singleton_eq_range] at e
    exact isArtinian_of_linearEquiv e
  -- an Artinian submodule of `A ⧸ Q` misses some `K̄ m`
  have hstep : ∀ N : Submodule A (A ⧸ Q), IsArtinian A N →
      ∃ m₀, N ⊓ Submodule.map π (K m₀) = ⊥ := by
    intro N _
    obtain ⟨_, ⟨m₀, rfl⟩, hmin⟩ := (wellFounded_lt (α := Submodule A N)).has_min
      (Set.range fun m => (Submodule.map π (K m)).comap N.subtype) ⟨_, 0, rfl⟩
    refine ⟨m₀, eq_bot_iff.2 fun y hy => ?_⟩
    obtain ⟨hyN, hyK⟩ := Submodule.mem_inf.1 hy
    have hall : ∀ m, y ∈ Submodule.map π (K m) := by
      intro m
      rcases le_total m m₀ with h | h
      · exact Submodule.map_mono (hKanti h) hyK
      · have hle : (Submodule.map π (K m)).comap N.subtype ≤
            (Submodule.map π (K m₀)).comap N.subtype :=
          Submodule.comap_mono (Submodule.map_mono (hKanti h))
        have heq := eq_of_le_of_not_lt hle (hmin _ ⟨m, rfl⟩)
        have hmem : (⟨y, hyN⟩ : N) ∈ (Submodule.map π (K m₀)).comap N.subtype := hyK
        rw [← heq] at hmem
        exact hmem
    obtain ⟨x₀, rfl⟩ := Submodule.mkQ_surjective Q y
    have hx₀ : ∀ m, x₀ ∈ K m := by
      intro m
      obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.1 (hall m)
      have hd : x₀ - x ∈ Q := by
        rw [← hπQ, map_sub, ← hxe, sub_self]
      have := (K m).add_mem hx (hQK m hd)
      simpa using this
    rw [Submodule.mem_bot]
    exact (hπQ x₀).2 (hKinf x₀ hx₀)
  have hnext : ∀ (n : ℕ) (N : Submodule A (A ⧸ Q)), IsArtinian A N →
      ∃ w ∈ K n, colon Q w = M ∧ N ⊓ Submodule.span A {π w} = ⊥ := by
    intro n N hN
    obtain ⟨m₀, hm₀⟩ := hstep N hN
    obtain ⟨w, hw, hwM⟩ := hgood (max n m₀)
    refine ⟨w, hKanti (le_max_left _ _) hw, hwM, eq_bot_iff.2 ?_⟩
    rw [← hm₀]
    refine inf_le_inf_left _ ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    exact Submodule.mem_map_of_mem (hKanti (le_max_right _ _) hw)
  choose! nxt hnK hnM hnN using hnext
  let Ns : ℕ → Submodule A (A ⧸ Q) := fun n =>
    Nat.rec (motive := fun _ => Submodule A (A ⧸ Q)) ⊥
      (fun n N => N ⊔ Submodule.span A {π (nxt n N)}) n
  let w : ℕ → A := fun n => nxt n (Ns n)
  have hNs_succ : ∀ n, Ns (n + 1) = Ns n ⊔ Submodule.span A {π (w n)} := fun n => rfl
  have hNs_art : ∀ n, IsArtinian A ↥(Ns n) := by
    intro n
    induction n with
    | zero => exact (inferInstance : IsArtinian A (⊥ : Submodule A (A ⧸ Q)))
    | succ n ih =>
      rw [hNs_succ]
      have := hart (w n) (hnM n _ ih)
      infer_instance
  have hwK : ∀ n, w n ∈ K n := fun n => hnK n _ (hNs_art n)
  have hwM : ∀ n, colon Q (w n) = M := fun n => hnM n _ (hNs_art n)
  have hwN : ∀ n, Ns n ⊓ Submodule.span A {π (w n)} = ⊥ := fun n => hnN n _ (hNs_art n)
  have hwmem : ∀ n, ∀ i < n, π (w i) ∈ Ns n := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      rw [hNs_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact Submodule.mem_sup_left (ih i h)
      · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  -- independence of the `A w̄ₙ`
  have hind : ∀ n (a : ℕ → A), (∑ i ∈ Finset.range (n + 1), a i * w i) ∈ Q →
      ∀ i ≤ n, a i ∈ M := by
    intro n
    induction n with
    | zero =>
      intro a ha i hi
      obtain rfl : i = 0 := by omega
      rw [← hwM 0, mem_colon]
      simpa using ha
    | succ n ih =>
      intro a ha i hi
      rw [Finset.sum_range_succ] at ha
      set s := ∑ i ∈ Finset.range (n + 1), a i * w i with hs_def
      have hs : π s ∈ Ns (n + 1) := by
        rw [hs_def, map_sum]
        refine Submodule.sum_mem _ fun i hi => ?_
        rw [← smul_eq_mul, map_smul]
        exact Submodule.smul_mem _ _ (hwmem _ i (Finset.mem_range.1 hi))
      have ht : π (a (n + 1) * w (n + 1)) ∈ Submodule.span A {π (w (n + 1))} := by
        rw [← smul_eq_mul, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      have hsum : π s + π (a (n + 1) * w (n + 1)) = 0 := by rw [← map_add, hπQ]; exact ha
      have ht0 : π (a (n + 1) * w (n + 1)) = 0 := by
        have hmem : π (a (n + 1) * w (n + 1)) ∈ Ns (n + 1) ⊓ Submodule.span A {π (w (n + 1))} := by
          refine Submodule.mem_inf.2 ⟨?_, ht⟩
          rw [(neg_eq_of_add_eq_zero_right hsum).symm]
          exact Submodule.neg_mem _ hs
        exact (Submodule.mem_bot A).1 ((hwN (n + 1)).le hmem)
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hi) with h | rfl
      · refine ih a ?_ i (by omega)
        rw [← hπQ]
        rw [ht0, add_zero] at hsum
        exact hsum
      · rw [← hwM (n + 1), mem_colon, ← hπQ]
        exact ht0
  -- the element `v = w₀` and the left ideal `H₀`
  set v := w 0 with hv_def
  set d : ℕ → A := fun k => v - w k with hd_def
  set H₀ : Ideal A := Q ⊔ Submodule.span A (Set.range d) with hH₀_def
  have hvK : ∀ m, v ∈ K m ⊔ H₀ := fun m => by
    have : v = w m + d m := by simp [d]
    rw [this]
    exact Submodule.add_mem_sup (hwK m)
      (Submodule.mem_sup_right (Submodule.subset_span ⟨m, rfl⟩))
  have hvH₀ : v ∉ H₀ := by
    intro hv
    obtain ⟨q, hq, h, hh, hqh⟩ := Submodule.mem_sup.1 hv
    obtain ⟨cf, hcf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hh
    set n := cf.support.sup id with hn
    have hsub : cf.support ⊆ Finset.range (n + 1) := fun i hi =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    have hh' : h = ∑ i ∈ Finset.range (n + 1), cf i * d i := by
      rw [← hcf, Finsupp.sum_of_support_subset cf hsub (fun i a => a • d i)
        (fun i _ => zero_smul A _)]
      rfl
    set a : ℕ → A := fun i => cf i + if i = 0 then 1 - ∑ j ∈ Finset.range (n + 1), cf j else 0
      with ha_def
    have ha : (∑ i ∈ Finset.range (n + 1), a i * w i) = q := by
      have hq' : q = v - h := eq_sub_of_add_eq hqh
      rw [hq', hh']
      simp only [ha_def, hd_def, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, ite_true, mul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_mul, sub_mul, one_mul]
      abel
    have hall := hind n a (ha ▸ hq)
    have h1 : (∑ i ∈ Finset.range (n + 1), a i) = 1 := by
      simp only [ha_def, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range,
        Nat.zero_lt_succ, ite_true]
      abel
    apply hM.1
    rw [Ideal.eq_top_iff_one, ← h1]
    exact Submodule.sum_mem _ fun i hi => hall i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  obtain ⟨H, hH₀H, hvH, hmax⟩ := exists_maximal_avoid hvH₀
  obtain ⟨b, hb⟩ := hreal M H v hM (hwM 0) (le_sup_left.trans hH₀H) hvH hmax
  have hbQ : b ∈ rAnn (Q : Set A) := fun q hq => (hb q).2 (hH₀H (Submodule.mem_sup_left hq))
  rw [hc] at hbQ
  obtain ⟨k, rfl⟩ := hbQ
  apply hvH
  have hKH : K k ≤ H := fun x hx => (hb x).1 (hmemK.1 hx k le_rfl)
  exact sup_le hKH hH₀H (hvK k)


/-! ### Finitely many simple types, and `r(Soc) ⊆ J` -/

section Semilocal

variable [IsSemisimpleRing (A ⧸ Ring.jacobson A)]

/-- **Finitely many types.**  Writing `1 = Σ μ_L` in `A ⧸ J` with `μ_L` in simple left ideals `L`
and lifting `μ_L` to `u_L ∈ A`, the colons `(J : u_L)` with `u_L ∉ J` are maximal left ideals, and
for left ideals `Q ⊊ K` some `w ∈ K` has `(Q : w)` equal to one of them (`w = u_L x` for an
`x ∈ K ∖ Q` with `J x ⊆ Q`). -/
theorem exists_types (hT : RevTNil A) :
    ∃ T : Finset (Ideal A), ∀ Q K : Ideal A, Q < K →
      ∃ M ∈ T, IsCoatom M ∧ ∃ w ∈ K, colon Q w = M := by
  classical
  have h1 : (1 : A ⧸ J) ∈ sSup {L : Submodule (A ⧸ J) (A ⧸ J) | IsSimpleModule (A ⧸ J) L} := by
    rw [IsSemisimpleModule.sSup_simples_eq_top]; exact Submodule.mem_top
  obtain ⟨s, hsS, hs1⟩ := Submodule.mem_sSup_iff_exists_finset.1 h1
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hs1
  choose u hu using fun L : Submodule (A ⧸ J) (A ⧸ J) =>
    Ideal.Quotient.mk_surjective (I := J) (μ L : A ⧸ J)
  refine ⟨s.image fun L => colon J (u L), fun Q K hQK => ?_⟩
  obtain ⟨x₀, hx₀K, hx₀Q⟩ := IsConcreteLE.exists_of_lt hQK
  obtain ⟨x, hxK, hxQ, hxJ⟩ := exists_jac_mul_mem hT hx₀K hx₀Q
  have hsumJ : 1 - ∑ L ∈ s, u L ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_sum]
    simp only [hu]
    rw [hμ, sub_self]
  obtain ⟨L, hLs, hLx⟩ : ∃ L ∈ s, u L * x ∉ Q := by
    by_contra hcon
    push Not at hcon
    apply hxQ
    have h := hxJ _ hsumJ
    rw [sub_mul, one_mul, Finset.sum_mul] at h
    have := Q.add_mem h (Submodule.sum_mem _ hcon)
    simpa using this
  have huL : u L ∉ J := fun h => hLx (hxJ _ h)
  have hcoat : IsCoatom (colon J (u L)) := by
    refine ⟨fun h => huL ?_, fun N hN => ?_⟩
    · have h1 : (1 : A) ∈ colon J (u L) := h ▸ Submodule.mem_top
      simpa [mem_colon] using h1
    obtain ⟨t', htN, ht'⟩ := IsConcreteLE.exists_of_lt hN
    have hat : IsAtom L := isSimpleModule_iff_isAtom.1 (hsS hLs)
    have hy : Ideal.Quotient.mk J t' * (μ L : A ⧸ J) ∈ L := L.smul_mem _ (μ L).property
    have hy0 : Ideal.Quotient.mk J t' * (μ L : A ⧸ J) ≠ 0 := by
      rw [← hu L, ← map_mul]
      exact fun h => ht' (mem_colon.2 (Ideal.Quotient.eq_zero_iff_mem.1 h))
    have hspan : Submodule.span (A ⧸ J) {Ideal.Quotient.mk J t' * (μ L : A ⧸ J)} = L :=
      (hat.le_iff.1 ((Submodule.span_singleton_le_iff_mem _ _).2 hy)).resolve_left
        (fun h => hy0 (Submodule.span_singleton_eq_bot.1 h))
    have hμmem : (μ L : A ⧸ J) ∈
        Submodule.span (A ⧸ J) {Ideal.Quotient.mk J t' * (μ L : A ⧸ J)} := by
      rw [hspan]; exact (μ L).property
    obtain ⟨tb, htb⟩ := Submodule.mem_span_singleton.1 hμmem
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective tb
    have h1N : 1 - t * t' ∈ N := hN.le (by
      rw [mem_colon, ← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_one, map_mul, hu,
        sub_mul, one_mul, mul_assoc, ← smul_eq_mul (Ideal.Quotient.mk J t), htb, sub_self])
    rw [Ideal.eq_top_iff_one]
    have := N.add_mem h1N (N.mul_mem_left t htN)
    simpa using this
  refine ⟨colon J (u L), Finset.mem_image_of_mem _ hLs, hcoat, u L * x,
    K.mul_mem_left _ hxK, ?_⟩
  have hle : colon J (u L) ≤ colon Q (u L * x) := fun r hr => by
    rw [mem_colon] at hr ⊢
    rw [← mul_assoc]
    exact hxJ _ hr
  refine ((hcoat.le_iff.1 hle).resolve_left fun h => hLx ?_)
  have h1 : (1 : A) ∈ colon Q (u L * x) := h ▸ Submodule.mem_top
  simpa [mem_colon] using h1

/-- **`r(Soc(_A A)) ⊆ J`**.  If `x ∉ J` kills the socle from the
right, lift a nonzero idempotent `ē ∈ (A ⧸ J) x̄` to `f = a x + j` (`j ∈ J`), and take a nonzero
`k ∈ A f` with `J k = 0`; then `k = k f = k j = k jⁿ = 0`. -/
theorem mem_jacobson_of_rAnn_socle (hT : RevTNil A) {x : A}
    (hx : ∀ k ∈ loewySeries A A 1, k * x = 0) : x ∈ J := by
  by_contra hxJ
  set Lb : Submodule (A ⧸ J) (A ⧸ J) := Submodule.span (A ⧸ J) {Ideal.Quotient.mk J x}
  obtain ⟨L', hc⟩ := exists_isCompl Lb
  have h1 : (1 : A ⧸ J) ∈ Lb ⊔ L' := hc.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨e, he, e', he', hee'⟩ := Submodule.mem_sup.1 h1
  have hidem : IsIdempotentElem e := by
    have h2 : e * e' = e - e * e := by
      rw [eq_sub_iff_add_eq, add_comm, ← mul_add, hee', mul_one]
    have h3 : e * e' ∈ Lb ⊓ L' := by
      refine Submodule.mem_inf.2 ⟨?_, L'.smul_mem e he'⟩
      rw [h2]
      exact Lb.sub_mem he (Lb.smul_mem e he)
    rw [hc.inf_eq_bot, Submodule.mem_bot, h2, sub_eq_zero] at h3
    exact h3.symm
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [zero_add] at hee'
    have hL' : L' = ⊤ := (Ideal.eq_top_iff_one _).2 (hee' ▸ he')
    have hLb : Lb = ⊥ := by simpa [hL'] using hc.inf_eq_bot
    exact hxJ (Ideal.Quotient.eq_zero_iff_mem.1 (Submodule.span_singleton_eq_bot.1 hLb))
  have hnil : ∀ y ∈ RingHom.ker (Ideal.Quotient.mk J), IsNilpotent y := by
    intro y hy
    rw [Ideal.mk_ker] at hy
    exact exists_pow_eq_zero hT hy
  obtain ⟨f, hf, hfe⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent (Ideal.Quotient.mk J) hnil e
    (Ideal.Quotient.mk_surjective e) hidem
  obtain ⟨ab, hab⟩ := Submodule.mem_span_singleton.1 he
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective ab
  have hj : f - a * x ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hfe, map_mul, ← hab, smul_eq_mul, sub_self]
  have hf0 : f ∉ (⊥ : Ideal A) := by
    rw [Submodule.mem_bot]
    rintro rfl
    exact he0 (by rw [← hfe, map_zero])
  obtain ⟨k, hkf, hk0, hkJ⟩ :=
    exists_jac_mul_mem hT (Q := ⊥) (Submodule.mem_span_singleton_self f) hf0
  have hkS : k ∈ loewySeries A A 1 :=
    mem_loewySeries_one_iff.2 fun j hj => (Submodule.mem_bot A).1 (hkJ j hj)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hkf
  set j := f - a * x
  have hkk : t • f = t • f * j := by
    have hkf' : t • f * f = t • f := by rw [smul_eq_mul, mul_assoc, hf.eq]
    have hax : t • f * (a * x) = 0 := by
      rw [← mul_assoc]; exact hx _ (mul_mem_loewySeries hkS a)
    calc t • f = t • f * f := hkf'.symm
      _ = t • f * (a * x) + t • f * j := by rw [← mul_add]; congr 1; simp [j]
      _ = t • f * j := by rw [hax, zero_add]
  have hpow : ∀ m : ℕ, t • f = t • f * j ^ m := by
    intro m
    induction m with
    | zero => rw [pow_zero, mul_one]
    | succ m ih => rw [pow_succ, ← mul_assoc, ← ih, ← hkk]
  obtain ⟨m, hm⟩ := exists_pow_eq_zero hT hj
  apply hk0
  rw [Submodule.mem_bot, hpow m, hm, mul_zero]

end Semilocal

/-! ### Local rings -/

section Local

variable [IsLocalRing A]

theorem colon_eq_jacobson {Q : Ideal A} {w : A} (hwQ : w ∉ Q) (hwJ : ∀ j ∈ J, j * w ∈ Q) :
    colon Q w = J := by
  refine ((IsLocalRing.isCoatom_jacobson.le_iff.1 fun r hr => hwJ r hr).resolve_left fun h => hwQ ?_)
  have h1 : (1 : A) ∈ colon Q w := h ▸ Submodule.mem_top
  simpa [mem_colon] using h1

/-- A local left IN ring is left uniform. -/
theorem eq_bot_or_eq_bot_of_inf_eq_bot (hIN : P_106.left A) {B C : Ideal A} (h : B ⊓ C = ⊥) :
    B = ⊥ ∨ C = ⊥ := by
  obtain ⟨b, c, hb, hc, h1⟩ := (hIN B C 1).1 fun x hx => by
    rw [h, Submodule.mem_bot] at hx; rw [hx, zero_mul]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one h1.symm with hu | hu
  · left
    exact eq_bot_iff.2 fun x hx => (Submodule.mem_bot A).2 (hu.mul_left_eq_zero.1 (hb x hx))
  · right
    exact eq_bot_iff.2 fun x hx => (Submodule.mem_bot A).2 (hu.mul_left_eq_zero.1 (hc x hx))

variable [IsSemisimpleRing (A ⧸ Ring.jacobson A)]

/-- **`Soc(_A A) J = 0`** in a local left IN ring with reverse T-nilpotent `J`
(the mirror of `J S₁ = 0` on the other side): otherwise every nonzero `y ∈ Soc` is `y' j` with
`0 ≠ y' ∈ Soc`, `j ∈ J` (uniformity), and iterating gives `y = y' jₙ ⋯ j₀ = 0`. -/
theorem socle_mul_jacobson (hT : RevTNil A) (hIN : P_106.left A) :
    ∀ k ∈ loewySeries A A 1, ∀ j ∈ J, k * j = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k₀, hk₀, j₀, hj₀, hy₀⟩ := hcon
  have hstep : ∀ y ∈ loewySeries A A 1, y ≠ 0 →
      ∃ y' ∈ loewySeries A A 1, y' ≠ 0 ∧ ∃ j ∈ J, y = y' * j := by
    intro y hy hy0
    have hne : Submodule.span A {y} ⊓ Submodule.span A {k₀ * j₀} ≠ ⊥ := by
      intro h
      rcases eq_bot_or_eq_bot_of_inf_eq_bot hIN h with h' | h'
      · exact hy0 (Submodule.span_singleton_eq_bot.1 h')
      · exact hy₀ (Submodule.span_singleton_eq_bot.1 h')
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨hzy, hzy₀⟩ := Submodule.mem_inf.1 hz
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hzy
    obtain ⟨t, hts⟩ := Submodule.mem_span_singleton.1 hzy₀
    have hsu : IsUnit s := (IsLocalRing.isUnit_or_mem_jacobson s).resolve_right fun hs =>
      hz0 ((mem_loewySeries_one_iff.1 hy) s hs)
    obtain ⟨u, rfl⟩ := hsu
    have hyeq : y = (↑u⁻¹ * t * k₀) * j₀ := by
      calc y = ↑u⁻¹ * ((u : A) • y) := by rw [smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul]
        _ = (↑u⁻¹ * t * k₀) * j₀ := by rw [← hts, smul_eq_mul]; noncomm_ring
    refine ⟨↑u⁻¹ * t * k₀, ?_, fun h => hy0 (by rw [hyeq, h, zero_mul]), j₀, hj₀, hyeq⟩
    rw [mul_assoc]
    exact (loewySeries A A 1).smul_mem _ ((loewySeries A A 1).smul_mem _ hk₀)
  choose! g hgS hg0 jj hjj hgeq using hstep
  let y : ℕ → A := fun n => Nat.rec (k₀ * j₀) (fun _ p => g p) n
  have hys : ∀ n, y (n + 1) = g (y n) := fun _ => rfl
  have hy : ∀ n, y n ∈ loewySeries A A 1 ∧ y n ≠ 0 := by
    intro n
    induction n with
    | zero => exact ⟨mul_mem_loewySeries hk₀ j₀, hy₀⟩
    | succ n ih => rw [hys]; exact ⟨hgS _ ih.1 ih.2, hg0 _ ih.1 ih.2⟩
  obtain ⟨n, hn⟩ := hT (fun i => jj (y i)) (fun i => hjj _ (hy i).1 (hy i).2)
  have hprod : ∀ m : ℕ,
      k₀ * j₀ = y (m + 1) * (List.ofFn (fun i : Fin (m + 1) => jj (y i))).reverse.prod := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.prod_cons, List.prod_nil, mul_one]
      exact hgeq _ (hy 0).1 (hy 0).2
    | succ m ih =>
      rw [ih, reverse_prod_ofFn_succ (fun i => jj (y i)), ← mul_assoc, hys (m + 1),
        ← hgeq _ (hy (m + 1)).1 (hy (m + 1)).2]
  exact hy₀ (by rw [hprod n, hn, mul_zero])

/-- **`l(J) ⊆ S_β`**, for `β` with `S_β J = 0 ≠ S_{β+1} J`.
Otherwise there is `w ∈ l(J) ∩ S_{β+1} ∖ S_β`.  With `v₀ ∈ S_{β+1}`, `v₀ b₀ ≠ 0` (`b₀ ∈ J`), the
left ideal `H₀ = S_β + A (w - v₀)` avoids `v₀`; a maximal such `H` is `l(b)` by IN, `w ∉ H` gives
`w b ≠ 0`, and `b ∈ J` (as `H ≠ 0`) contradicts `w ∈ l(J)`. -/
theorem lAnn_jacobson_le (hT : RevTNil A) (hIN : P_106.left A) {β : Ordinal.{u}}
    (hβ : ∀ x ∈ loewySeries A A β, ∀ j ∈ J, x * j = 0) {v₀ b₀ : A}
    (hv₀ : v₀ ∈ loewySeries A A (β + 1)) (hb₀ : b₀ ∈ J) (hvb₀ : v₀ * b₀ ≠ 0) :
    lAnn (J : Set A) ≤ loewySeries A A β := by
  intro x hx
  by_contra hxS
  set Sβ := loewySeries A A β
  obtain ⟨w, hwK, hwS, -⟩ := exists_jac_mul_mem hT (Q := Sβ) (K := lAnn (J : Set A) ⊔ Sβ)
    (Submodule.mem_sup_left hx) hxS
  have hwl : ∀ j ∈ J, w * j = 0 := by
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hwK
    intro j hj
    rw [add_mul, mem_lAnn.1 hp j hj, hβ q hq j hj, add_zero]
  have hv₀J : ∀ j ∈ J, j * v₀ ∈ Sβ := (mem_loewySeries_add_one_iff β).1 hv₀
  have hv₀S : v₀ ∉ Sβ := fun h => hvb₀ (hβ v₀ h b₀ hb₀)
  have hwb₀ : w * b₀ = 0 := hwl b₀ hb₀
  by_cases hcase : v₀ ∈ Sβ ⊔ Submodule.span A {w}
  · obtain ⟨q, hq, y, hy, rfl⟩ := Submodule.mem_sup.1 hcase
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
    apply hvb₀
    rw [add_mul, hβ q hq b₀ hb₀, smul_eq_mul, mul_assoc, hwb₀, mul_zero, zero_add]
  set H₀ : Ideal A := Sβ ⊔ Submodule.span A {w - v₀}
  have hvH₀ : v₀ ∉ H₀ := by
    intro hv
    obtain ⟨q, hq, y, hy, hqy⟩ := Submodule.mem_sup.1 hv
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have key : (1 + r) * v₀ = q + r * w := by
      rw [smul_eq_mul, mul_sub] at hqy
      rw [add_mul, one_mul]
      nth_rw 1 [← hqy]
      abel
    rcases IsLocalRing.isUnit_or_mem_jacobson (1 + r) with ⟨u, hu⟩ | hJr
    · apply hcase
      have h' : v₀ = ↑u⁻¹ * ((1 + r) * v₀) := by
        rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
      rw [key, mul_add, ← mul_assoc] at h'
      rw [h']
      exact Submodule.add_mem_sup (by simpa using Sβ.smul_mem (↑u⁻¹ : A) hq)
        (Submodule.mem_span_singleton.2 ⟨_, smul_eq_mul _ _⟩)
    · have hr : IsUnit r := (IsLocalRing.isUnit_or_mem_jacobson r).resolve_right fun h => by
        have h1 : (1 : A) ∈ J := by
          have := (Ring.jacobson A).sub_mem hJr h
          simpa using this
        exact (Ring.jacobson_lt_top A).ne ((Ideal.eq_top_iff_one _).2 h1)
      apply hwS
      have h1 : r * w ∈ Sβ := by
        have := Sβ.sub_mem (hv₀J _ hJr) hq
        rwa [key, add_sub_cancel_left] at this
      obtain ⟨u, rfl⟩ := hr
      have := Sβ.smul_mem (↑u⁻¹ : A) h1
      rwa [smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul] at this
  obtain ⟨H, hH₀H, hvH, hmax⟩ := exists_maximal_avoid hvH₀
  obtain ⟨b, hb⟩ := real_of_IN hIN IsLocalRing.isCoatom_jacobson (colon_eq_jacobson hv₀S hv₀J)
    (le_sup_left.trans hH₀H) hvH hmax (fun q hq => hβ q hq b₀ hb₀) hvb₀
  have hwvH : w - v₀ ∈ H := hH₀H (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hwH : w ∉ H := fun h => hvH (by have := H.sub_mem h hwvH; simpa using this)
  have hbJ : b ∈ J := (IsLocalRing.isUnit_or_mem_jacobson b).resolve_left fun hu => by
    have h0 := (hb (w - v₀)).2 hwvH
    rw [hu.mul_left_eq_zero, sub_eq_zero] at h0
    exact hvb₀ (h0 ▸ hwb₀)
  exact hwH ((hb w).1 (hwl b hbJ))

end Local

/-! ### The two main theorems (stated for left ideals, i.e. mirrored) -/

/-- **Dual case** (mirror of `T_101263`): a countable ring with reverse T-nilpotent radical
(`P_82.right`) in which every left ideal is a left annihilator (`P_91.left`) is semiprimary. -/
theorem isSemiprimaryRing_of_dual [Countable A] (hP : P_82.right A) (hD : P_91.left A) :
    IsSemiprimaryRing A := by
  have hss := isSemisimpleRing_of_P_82_right hP
  have hT := revTNil_of_P_82_right hP
  refine ⟨hss, ?_⟩
  rcases subsingleton_or_nontrivial A with h | h
  · exact ⟨1, Subsingleton.elim _ _⟩
  have hQ : ∀ x, (∀ y ∈ rAnn (loewySeries A A 1 : Set A), x * y = 0) →
      x ∈ loewySeries A A 1 := by
    intro x hx
    have hmem : x ∈ {x : A | ∀ y : A, (∀ b ∈ loewySeries A A 1, b * y = 0) → x * y = 0} :=
      fun y hy => hx y hy
    rw [hD (loewySeries A A 1)] at hmem
    exact hmem
  obtain ⟨T, hT'⟩ := exists_types hT
  obtain ⟨F, hFQ, hF⟩ := exists_finset_lAnn_le (loewySeries A A 1) T hQ
    (fun K hK => hT' _ K hK) (fun M H v _ _ _ hvH hmax => real_of_dual hD hvH hmax)
  exact isNilpotent_jacobson_of_one hT F (fun f hf => mem_jacobson_of_rAnn_socle hT (hFQ f hf)) hF

/-- **Local case** (mirror of `T_101262`): a countable local ring with reverse T-nilpotent radical
(`P_82.right`) satisfying the left Ikeda–Nakayama condition (`P_106.left`) is semiprimary. -/
theorem isSemiprimaryRing_of_local [Countable A] [IsLocalRing A] (hP : P_82.right A)
    (hIN : P_106.left A) : IsSemiprimaryRing A := by
  have hss := isSemisimpleRing_of_P_82_right hP
  have hT := revTNil_of_P_82_right hP
  refine ⟨hss, ?_⟩
  by_cases hJ0 : J = ⊥
  · exact ⟨1, by rw [Submodule.pow_one, hJ0]; rfl⟩
  obtain ⟨j₀, hj₀, hj₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
  set B := {γ : Ordinal.{u} | ∃ x ∈ loewySeries A A γ, ∃ j ∈ J, x * j ≠ 0} with hB
  obtain ⟨l, hl, -⟩ := exists_top hT
  have hBne : B.Nonempty := ⟨l + 1, 1, hl ▸ Submodule.mem_top, j₀, hj₀, by rwa [one_mul]⟩
  have hεB : sInf B ∈ B := csInf_mem hBne
  have hltB : ∀ γ < sInf B, γ ∉ B := fun γ hγ => notMem_of_lt_csInf hγ (OrderBot.bddBelow _)
  have hS1 := socle_mul_jacobson hT hIN
  obtain ⟨β, hβε⟩ : ∃ β, sInf B = β + 1 := by
    rcases Ordinal.zero_or_succ_or_isSuccLimit (sInf B) with h0 | ⟨β, hβ⟩ | hlim
    · exfalso
      obtain ⟨x, hx, j, -, hxj⟩ := hεB
      rw [h0, loewySeries_zero, Submodule.mem_bot] at hx
      exact hxj (by rw [hx, zero_mul])
    · exact ⟨β, by rw [← hβ, Order.succ_eq_add_one]⟩
    · exfalso
      obtain ⟨x, hx, j, hj, hxj⟩ := hεB
      obtain ⟨γ, hγ, hxγ⟩ := (mem_loewySeries_limit hlim).1 hx
      exact hltB γ hγ ⟨x, hxγ, j, hj, hxj⟩
  have hβ : ∀ x ∈ loewySeries A A β, ∀ j ∈ J, x * j = 0 := by
    intro x hx j hj
    by_contra h
    exact hltB β (hβε ▸ Order.lt_add_one_iff.2 le_rfl) ⟨x, hx, j, hj, h⟩
  have hβ1 : 1 ≤ β := by
    rw [Order.one_le_iff_pos, pos_iff_ne_zero]
    rintro rfl
    obtain ⟨x, hx, j, hj, hxj⟩ := hεB
    rw [hβε, zero_add] at hx
    exact hxj (hS1 x hx j hj)
  obtain ⟨v₀, hv₀, b₀, hb₀, hvb₀⟩ := hεB
  rw [hβε] at hv₀
  have hFc := lAnn_jacobson_le hT hIN hβ hv₀ hb₀ hvb₀
  set Q : Ideal A := lAnn (J : Set A) with hQdef
  have hQeq : Q = loewySeries A A β :=
    le_antisymm hFc fun x hx => mem_lAnn.2 fun j hj => hβ x hx j hj
  have hQ : ∀ x, (∀ y ∈ rAnn (Q : Set A), x * y = 0) → x ∈ Q := fun x hx =>
    mem_lAnn.2 fun j hj => hx j fun q hq => mem_lAnn.1 hq j hj
  obtain ⟨F, hFQ, hF⟩ := exists_finset_lAnn_le Q {J} hQ
    (fun K hK => by
      obtain ⟨x₀, hx₀K, hx₀Q⟩ := IsConcreteLE.exists_of_lt hK
      obtain ⟨w, hwK, hwQ, hwJ⟩ := exists_jac_mul_mem hT hx₀K hx₀Q
      exact ⟨J, Finset.mem_singleton_self _, IsLocalRing.isCoatom_jacobson, w, hwK,
        colon_eq_jacobson hwQ hwJ⟩)
    (fun M H v hM hvM hQH hvH hmax => by
      have hvQ : v ∉ Q := fun h => hvH (hQH h)
      obtain ⟨b₀, hb₀, hvb₀⟩ : ∃ b₀ ∈ rAnn (Q : Set A), v * b₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hvQ (hQ v h)
      exact real_of_IN hIN hM hvM hQH hvH hmax hb₀ hvb₀)
  have h1 : (1 : A) ∉ (⊥ : Ideal A) := by rw [Submodule.mem_bot]; exact one_ne_zero
  obtain ⟨k, -, hk0, hkJ⟩ := exists_jac_mul_mem hT (Q := ⊥) (K := ⊤) Submodule.mem_top h1
  have hkQ : k ∈ Q := hQeq ▸ loewySeries_mono hβ1
    (mem_loewySeries_one_iff.2 fun j hj => (Submodule.mem_bot A).1 (hkJ j hj))
  have hFJ : ∀ f ∈ F, f ∈ J := fun f hf => (IsLocalRing.isUnit_or_mem_jacobson f).resolve_left fun hu =>
    hk0 ((Submodule.mem_bot A).2 (hu.mul_left_eq_zero.1 (hFQ f hf k hkQ)))
  exact isNilpotent_jacobson_of_add hT F hFJ hβ fun y hy => hQeq ▸ hF y hy

end CountablePerfect

end DartLean
