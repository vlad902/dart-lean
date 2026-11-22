module

public import DartLean.Slop.Distributive.SerialOre
public import DartLean.Slop.CSContinuous.PInjUniformCSHelpers

@[expose] public section

/-!
# Nakayama (Artinian serial) rings are CS

`NakayamaCS.isCSRing_of_fam`: a left Artinian ring with a complete family of orthogonal
idempotents `eᵢ` such that every `S eᵢ` and every `eᵢ S` is uniserial (`SerialOre.Fam`; it exists
for every ring serial on both sides, `SerialOre.exists_fam`) is **left CS**.

Elementwise proof, by well-founded induction on the left ideal `I`, inside the summands
`S g_T`, `g_T = ∑_{m ∈ T} e_m`:

1. *Pure elements.*  For `u = e_v u`, `S u` is a quotient of `S e_v`, hence uniserial.
2. *Nakayama splitting.*  Pick a pure `u ∈ I` with `S u` of maximal length.  Some `·e_k` is
   injective on `S u` (the kernels form a chain with zero intersection); then `I e_k ⊆ S (u e_k)`
   (length count in the chain `S e_k`), so `I = S u ⊕ I₁` with `I₁ = {y ∈ I | y e_k = 0}`.
3. *Graph summand.*  Choose `k` so that moreover `u e_k S` is largest among the `u e_m S`
   (`m` with `·e_m` injective on `S u`) in the chain `e_v S`.  Then every `u e_m ∈ u e_k S`
   (the right seriality of `e_v S` handles the remaining `m`: a map from `S u e_k` to `S u e_m`
   that cannot be extended forces `·e_m` injective), and `h₀ = e_k + ∑_{m ≠ k} e_k r_m e_m` is an
   idempotent with `u ∈ S h₀`, `S h₀ ≅ S e_k` uniserial and `S g_T = S h₀ ⊕ S g_{T ∖ k}`.
4. *Induction.*  `I₁ ⊆ S g_{T ∖ k}` is essential in a summand `D₁` of `S g_{T ∖ k}`, and
   `I = S u ⊕ I₁` is essential in the summand `S h₀ ⊕ D₁` of `S g_T`.

This is Y. Baba and K. Oshiro, *Classical Artinian Rings and Related Topics*, World Scientific
(2009), Theorem 8.1.7 (5) ⟹ (4) for the module `_SS`, with the injective-hull/generalized
injectivity argument replaced by the explicit graph summand of step 3.
-/

universe u

namespace DartLean

namespace NakayamaCS

open NoethSerial SerialOre

section Generic

/-- A total transitive relation on a nonempty finset has a maximum. -/
theorem exists_max_of_total {α : Type*} (r : α → α → Prop) (htot : ∀ a b, r a b ∨ r b a)
    (htrans : ∀ a b c, r a b → r b c → r a c) :
    ∀ (s : Finset α), s.Nonempty → ∃ k ∈ s, ∀ m ∈ s, r m k := by
  classical
  intro s hs
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, fun m hm => by
      rw [Finset.mem_singleton] at hm; subst hm; rcases htot m m with h | h <;> exact h⟩
  | cons a s ha hs ih =>
    obtain ⟨k, hk, hmax⟩ := ih
    rcases htot a k with h | h
    · refine ⟨k, Finset.mem_cons_of_mem hk, fun m hm => ?_⟩
      rcases Finset.mem_cons.mp hm with rfl | hm
      · exact h
      · exact hmax m hm
    · refine ⟨a, Finset.mem_cons_self _ _, fun m hm => ?_⟩
      rcases Finset.mem_cons.mp hm with rfl | hm
      · rcases htot m m with h' | h' <;> exact h'
      · exact htrans _ _ _ (hmax m hm) h

end Generic

variable {S : Type u} [Ring S]

section Chain

/-- Elementwise chains give chains of submodules. -/
theorem le_or_le_of_chain {X : Submodule S S}
    (hch : ∀ a ∈ X, ∀ b ∈ X, (∃ r, a = r * b) ∨ (∃ r, b = r * a)) {N N' : Submodule S S}
    (hN : N ≤ X) (hN' : N' ≤ X) : N ≤ N' ∨ N' ≤ N := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hNN', hN'N⟩ := hcon
  obtain ⟨a, haN, haN'⟩ := IsConcreteLE.not_le_iff_exists.mp hNN'
  obtain ⟨b, hbN', hbN⟩ := IsConcreteLE.not_le_iff_exists.mp hN'N
  rcases hch a (hN haN) b (hN' hbN') with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact haN' (hr ▸ N'.smul_mem r hbN')
  · exact hbN (hr ▸ N.smul_mem r haN)

/-- For a pure `u = e u` with `S e` uniserial, `S u` is uniserial. -/
theorem chain_span_of_pure {e u : S} (hcu : CU e) (he : e * e = e) (hu : e * u = u) :
    ∀ a ∈ Ideal.span {u}, ∀ b ∈ Ideal.span {u}, (∃ r, a = r * b) ∨ (∃ r, b = r * a) := by
  intro a ha b hb
  obtain ⟨α, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  obtain ⟨β, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  rcases hcu (α * e) (β * e) (by rw [mul_assoc, he]) (by rw [mul_assoc, he]) with
    ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl ⟨r, by rw [← hu, ← mul_assoc, hr]; simp only [mul_assoc]⟩
  · exact Or.inr ⟨r, by rw [← hu, ← mul_assoc, hr]; simp only [mul_assoc]⟩

end Chain

section Length

variable [IsArtinianRing S]

/-- The length of `S x`. -/
noncomputable def ell (x : S) : ℕ∞ := Order.height (Ideal.span {x} : Submodule S S)

theorem ell_ne_top (x : S) : ell x ≠ ⊤ :=
  ((Ideal.span {x} : Submodule S S).height_lt_top).ne

theorem ell_lt_of_lt {a b : S} (h : (Ideal.span {a} : Submodule S S) < Ideal.span {b}) :
    ell a < ell b :=
  Submodule.height_strictMono h

omit [IsArtinianRing S] in
theorem ell_le_top (x : S) : ell x ≤ Order.height (⊤ : Submodule S S) :=
  Order.height_mono le_top

/-- Right multiplication `span {x} → span {x * e}`. -/
noncomputable def rmul (x e : S) : (Ideal.span {x} : Submodule S S) →ₗ[S] (Ideal.span {x * e} : Submodule S S) :=
  (LinearMap.toSpanSingleton S S e).restrict (p := Ideal.span {x}) (q := Ideal.span {x * e})
    (fun y hy => by
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      exact Ideal.mem_span_singleton'.mpr ⟨s, by simp [mul_assoc]⟩)

omit [IsArtinianRing S] in
theorem rmul_apply (x e : S) (y : (Ideal.span {x} : Submodule S S)) :
    (rmul x e y : S) = (y : S) * e := rfl

omit [IsArtinianRing S] in
theorem ell_mul_le (x e : S) : ell (x * e) ≤ ell x := by
  unfold ell
  rw [← Module.length_submodule, ← Module.length_submodule]
  refine Module.length_le_of_surjective (rmul x e) ?_
  rintro ⟨z, hz⟩
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  refine ⟨⟨s * x, Ideal.mem_span_singleton'.mpr ⟨s, rfl⟩⟩, Subtype.ext ?_⟩
  rw [rmul_apply]; exact mul_assoc _ _ _

omit [IsArtinianRing S] in
theorem ell_le_mul (x e : S) (hinj : ∀ s : S, s * x * e = 0 → s * x = 0) : ell x ≤ ell (x * e) := by
  unfold ell
  rw [← Module.length_submodule, ← Module.length_submodule]
  refine Module.length_le_of_injective (rmul x e) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨y, hy⟩ h0
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  have : s * x * e = 0 := by
    have := congrArg Subtype.val h0
    rwa [rmul_apply] at this
  exact Subtype.ext (hinj s this)

end Length

section Main

variable {ι : Type*} [Fintype ι] {e : ι → S}

omit [Fintype ι] in
theorem gT_erase [DecidableEq ι] {T : Finset ι} {k : ι} (hk : k ∈ T) :
    DartLean.PInjCS.eT e T = e k + DartLean.PInjCS.eT e (T.erase k) := by
  unfold DartLean.PInjCS.eT; rw [Finset.add_sum_erase _ _ hk]

variable (hco : CompleteOrthogonalIdempotents e)
include hco

theorem e_mul_e [DecidableEq ι] (i j : ι) : e i * e j = if i = j then e i else 0 := by
  split_ifs with h
  · subst h; exact (hco.idem i).eq
  · exact hco.ortho h

theorem gT_mul_e [DecidableEq ι] (T : Finset ι) (k : ι) : DartLean.PInjCS.eT e T * e k = if k ∈ T then e k else 0 := by
  unfold DartLean.PInjCS.eT
  rw [Finset.sum_mul]
  simp_rw [e_mul_e hco]
  rw [Finset.sum_ite_eq']

theorem e_mul_gT [DecidableEq ι] (T : Finset ι) (k : ι) : e k * DartLean.PInjCS.eT e T = if k ∈ T then e k else 0 := by
  unfold DartLean.PInjCS.eT
  rw [Finset.mul_sum]
  simp_rw [e_mul_e hco]
  rw [Finset.sum_ite_eq]

theorem gT_univ : DartLean.PInjCS.eT e Finset.univ = 1 := hco.complete

theorem gT_mul_gT {T' T : Finset ι} (h : T' ⊆ T) : DartLean.PInjCS.eT e T' * DartLean.PInjCS.eT e T = DartLean.PInjCS.eT e T' := by
  classical
  unfold DartLean.PInjCS.eT
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [show (∑ i ∈ T, e i) = DartLean.PInjCS.eT e T from rfl, e_mul_gT hco, ite_eq_left (h hm)]


theorem mul_gT_mul {T : Finset ι} {x : S} (hx : x * DartLean.PInjCS.eT e T = x) {k : ι} (hk : k ∉ T) :
    x * e k = 0 := by
  classical
  rw [← hx, mul_assoc, gT_mul_e hco, ite_eq_right hk, mul_zero]

theorem sum_mul_e (x : S) : ∑ m, x * e m = x := by
  rw [← Finset.mul_sum, hco.complete, mul_one]

theorem sum_e_mul (x : S) : ∑ m, e m * x = x := by
  rw [← Finset.sum_mul, hco.complete, one_mul]

/-- **`K₀ ≠ ∅`.**  For a pure `u ≠ 0`, right multiplication by some `e_k` is injective on
`S u`. -/
theorem exists_inj (hcu : ∀ i, CU (e i)) {v : ι} {u : S} (hu : e v * u = u) (hu0 : u ≠ 0) :
    ∃ k, ∀ s : S, s * u * e k = 0 → s * u = 0 := by
  classical
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hu0
    rw [← sum_e_mul hco u, h, Finset.sum_empty]
  let K : ι → Submodule S S := fun m =>
    Ideal.span {u} ⊓ LinearMap.ker (LinearMap.toSpanSingleton S S (e m))
  have hch := chain_span_of_pure (hcu v) (hco.idem v).eq hu
  obtain ⟨k, -, hk⟩ := exists_max_of_total (fun m m' => K m' ≤ K m)
    (fun a b => (le_or_le_of_chain hch (inf_le_left : K b ≤ _) (inf_le_left : K a ≤ _)))
    (fun a b c hab hbc => hbc.trans hab) Finset.univ hne
  refine ⟨k, fun s hs => ?_⟩
  have hmem : s * u ∈ K k := ⟨Ideal.mem_span_singleton'.mpr ⟨s, rfl⟩, by
    change s * u * e k = 0; exact hs⟩
  rw [← sum_mul_e hco (s * u)]
  refine Finset.sum_eq_zero fun m _ => ?_
  exact (hk m (Finset.mem_univ m) hmem).2

variable [IsArtinianRing S]

/-- **The main induction.** -/
theorem main (hcu : ∀ i, CU (e i)) (hru : ∀ i, RU (e i)) (I : Ideal S) :
    ∀ T : Finset ι, I ≤ Ideal.span {DartLean.PInjCS.eT e T} →
      ∃ D D' : Ideal S, D ⊓ D' = ⊥ ∧ D ⊔ D' = Ideal.span {DartLean.PInjCS.eT e T} ∧ IsEssentialIn I D := by
  classical
  induction I using WellFoundedLT.induction with
  | _ I ih => ?_
  intro T hIT
  by_cases hI : I = ⊥
  · subst hI
    exact ⟨⊥, Ideal.span {DartLean.PInjCS.eT e T}, bot_inf_eq _, bot_sup_eq _,
      ⟨le_rfl, fun K hK hK0 => absurd (le_bot_iff.mp hK) hK0⟩⟩
  have hmemT : ∀ x, x ∈ Ideal.span {DartLean.PInjCS.eT e T} ↔ x * DartLean.PInjCS.eT e T = x := fun x =>
    TauCeti.mem_span_singleton_iff_mul_eq_self (gT_mul_gT hco subset_rfl)
  -- a nonzero pure element
  obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨v₁, -, hv₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_e_mul hco y).symm ▸ hy0 : ∑ m, e m * y ≠ 0)
  set P : Set S := {x | x ∈ I ∧ ∃ v, e v * x = x} with hP
  have hpure : ∀ (v : ι) {x : S}, x ∈ I → e v * x ∈ P := fun v x hx =>
    ⟨I.smul_mem (e v) hx, v, by rw [← mul_assoc, (hco.idem v).eq]⟩
  -- a pure element of maximal length
  set f : S → ℕ := fun x => (ell x).toNat
  have hbdd : BddAbove (f '' P) := ⟨(Order.height (⊤ : Submodule S S)).toNat, by
    rintro _ ⟨x, -, rfl⟩
    exact ENat.toNat_le_toNat (ell_le_top x) (Submodule.height_lt_top ⊤).ne⟩
  obtain ⟨u, ⟨huI, v, hvu⟩, hfu⟩ := Nat.sSup_mem ⟨_, Set.mem_image_of_mem f (hpure v₁ hyI)⟩ hbdd
  have hmax : ∀ x ∈ P, ell x ≤ ell u := fun x hx => by
    have h := le_csSup hbdd (Set.mem_image_of_mem f hx)
    rw [← hfu] at h
    rwa [← ENat.natCast_toNat (ell_ne_top x), ← ENat.natCast_toNat (ell_ne_top u), Nat.cast_le]
  have hu0 : u ≠ 0 := by
    intro h0
    have h1 := hmax _ (hpure v₁ hyI)
    have h2 : ell (0 : S) < ell (e v₁ * y) := ell_lt_of_lt (by
      rw [Ideal.span_singleton_eq_bot.mpr rfl]
      exact bot_lt_iff_ne_bot.mpr (fun h => hv₁ (Ideal.span_singleton_eq_bot.mp h)))
    rw [h0] at h1
    exact absurd h1 (not_le.mpr h2)
  -- the injective indices and the choice of `k`
  set K₀ : Finset ι := Finset.univ.filter fun m => ∀ s : S, s * u * e m = 0 → s * u = 0
  have hK₀ne : K₀.Nonempty := by
    obtain ⟨k, hk⟩ := exists_inj hco hcu hvu hu0
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  have hrow : ∀ m, e v * (u * e m) = u * e m := fun m => by rw [← mul_assoc, hvu]
  obtain ⟨k, hkK, hkmax⟩ := exists_max_of_total (fun m m' => ∃ r, u * e m = u * e m' * r)
    (fun a b => hru v _ _ (hrow a) (hrow b))
    (fun a b c ⟨r, hr⟩ ⟨r', hr'⟩ => ⟨r' * r, by rw [hr, hr', mul_assoc]⟩) K₀ hK₀ne
  have hkinj : ∀ s : S, s * u * e k = 0 → s * u = 0 := (Finset.mem_filter.mp hkK).2
  set w := u * e k with hw
  have hw0 : w ≠ 0 := fun h => hu0 (by simpa using hkinj 1 (by rw [one_mul]; exact h))
  have hwe : w * e k = w := by rw [hw, mul_assoc, (hco.idem k).eq]
  -- every `u e_m` lies in `w S`
  have hall : ∀ m, ∃ r, u * e m = w * r := by
    intro m
    by_cases hm : m ∈ K₀
    · exact hkmax m hm
    · rcases hru v _ _ (hrow m) (hrow k) with h | ⟨r, hr⟩
      · exact h
      · exfalso; apply hm
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun s hs => hkinj s ?_⟩
        rw [mul_assoc, hr, ← mul_assoc, ← mul_assoc, hs, zero_mul]
  choose r hr using hall
  -- `k ∈ T`
  have huT : u * DartLean.PInjCS.eT e T = u := (hmemT u).mp (hIT huI)
  have hkT : k ∈ T := by
    by_contra hkT
    exact hw0 (mul_gT_mul hco huT hkT)
  set T' := T.erase k with hT'
  set g' := DartLean.PInjCS.eT e T' with hg'
  -- the graph idempotent
  set ψ : S := ∑ m ∈ T', e k * r m * e m with hψ
  set h₀ : S := e k + ψ with hh₀
  have hekψ : e k * ψ = ψ := by
    rw [hψ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, ← mul_assoc, (hco.idem k).eq]
  have hψek : ψ * e k = 0 := by
    rw [hψ, Finset.sum_mul]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [mul_assoc, hco.ortho (Finset.ne_of_mem_erase hm), mul_zero]
  have hψg' : ψ * g' = ψ := by
    rw [hψ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [mul_assoc, e_mul_gT hco, ite_eq_left hm]
  have hg'ek : g' * e k = 0 := by
    rw [hg', gT_mul_e hco, ite_eq_right (Finset.notMem_erase k T)]
  have hekh₀ : e k * h₀ = h₀ := by rw [hh₀, mul_add, (hco.idem k).eq, hekψ]
  have hh₀ek : h₀ * e k = e k := by rw [hh₀, add_mul, (hco.idem k).eq, hψek, add_zero]
  have hψh₀ : ψ * h₀ = 0 := by
    rw [hh₀, mul_add, hψek, zero_add]
    calc ψ * ψ = ψ * (e k * ψ) := by rw [hekψ]
      _ = 0 := by rw [← mul_assoc, hψek, zero_mul]
  have hh₀h₀ : h₀ * h₀ = h₀ := by
    calc h₀ * h₀ = (e k + ψ) * h₀ := by rw [hh₀]
      _ = e k * h₀ + ψ * h₀ := add_mul _ _ _
      _ = h₀ := by rw [hekh₀, hψh₀, add_zero]
  have hwh₀ : w * h₀ = u := by
    rw [hh₀, mul_add, hwe, hψ, Finset.mul_sum]
    have : ∀ m ∈ T', w * (e k * r m * e m) = u * e m := fun m _ => by
      rw [← mul_assoc, ← mul_assoc, hwe, ← hr m, mul_assoc, (hco.idem m).eq]
    rw [Finset.sum_congr rfl this, hw, ← Finset.mul_sum, ← mul_add]
    have : e k + ∑ m ∈ T', e m = DartLean.PInjCS.eT e T := (gT_erase (e := e) hkT).symm
    rw [this, huT]
  have hmemh₀ : ∀ x, x ∈ Ideal.span {h₀} ↔ x * h₀ = x := fun x =>
    TauCeti.mem_span_singleton_iff_mul_eq_self hh₀h₀
  have hg'idem : g' * g' = g' := gT_mul_gT hco subset_rfl
  have hmemg' : ∀ x, x ∈ Ideal.span {g'} ↔ x * g' = x := fun x =>
    TauCeti.mem_span_singleton_iff_mul_eq_self hg'idem
  have huh₀ : u ∈ Ideal.span {h₀} := (hmemh₀ u).mpr (by rw [← hwh₀, mul_assoc, hh₀h₀])
  -- the splitting `I = S u ⊕ I₁`
  have hsplit : ∀ z ∈ I, ∃ s, z * e k = s * w := by
    have hpure_mem : ∀ x ∈ P, ∃ s, x * e k = s * w := by
      intro x hx
      have hxI := hx.1
      have hxe : x * e k * e k = x * e k := by rw [mul_assoc, (hco.idem k).eq]
      rcases hcu k _ _ hxe hwe with h | ⟨t, ht⟩
      · exact h
      · by_cases hxw : x * e k ∈ (Ideal.span {w} : Submodule S S)
        · obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hxw
          exact ⟨s, hs.symm⟩
        · exfalso
          have hlt : (Ideal.span {w} : Submodule S S) < Ideal.span {x * e k} := by
            refine lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr
              (Ideal.mem_span_singleton'.mpr ⟨t, ht.symm⟩)) fun h => hxw ?_
            rw [h]; exact Ideal.mem_span_singleton_self _
          have h1 := ell_lt_of_lt hlt
          have h2 := ell_mul_le x (e k)
          have h3 := hmax x hx
          have h4 := ell_le_mul u (e k) hkinj
          exact absurd (h1.trans_le (h2.trans (h3.trans h4))) (lt_irrefl _)
    intro z hz
    have : ∀ m, ∃ s, e m * z * e k = s * w := fun m => hpure_mem _ (hpure m hz)
    choose s hs using this
    refine ⟨∑ m, s m, ?_⟩
    rw [← sum_e_mul hco z, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => hs m
  set I₁ : Ideal S := I ⊓ LinearMap.ker (LinearMap.toSpanSingleton S S (e k)) with hI₁
  have hmemI₁ : ∀ z, z ∈ I₁ ↔ z ∈ I ∧ z * e k = 0 := fun z => Iff.rfl
  have hI₁lt : I₁ < I := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    have : u ∈ I₁ := h ▸ huI
    exact hw0 ((hmemI₁ u).mp this).2
  have hI₁T' : I₁ ≤ Ideal.span {g'} := by
    intro z hz
    obtain ⟨hzI, hz0⟩ := (hmemI₁ z).mp hz
    have hzT := (hmemT z).mp (hIT hzI)
    rw [hmemg', hg', ← sub_eq_iff_eq_add'.mpr (gT_erase (e := e) hkT), mul_sub, hzT, hz0, sub_zero]
  obtain ⟨D₁, D₁', hD₁inf, hD₁sup, hD₁ess⟩ := ih I₁ hI₁lt T' hI₁T'
  have hD₁le : D₁ ≤ Ideal.span {g'} := hD₁sup ▸ le_sup_left
  have hD₁'le : D₁' ≤ Ideal.span {g'} := hD₁sup ▸ le_sup_right
  -- `S h₀ ∩ S g' = 0`
  have hdisj : ∀ z, z ∈ Ideal.span {h₀} → z ∈ Ideal.span {g'} → z = 0 := by
    intro z hz hz'
    have h1 := (hmemh₀ z).mp hz
    have h2 := (hmemg' z).mp hz'
    have hzek : z * e k = 0 := by rw [← h2, mul_assoc, hg'ek, mul_zero]
    rw [← h1, ← hekh₀, ← mul_assoc, hzek, zero_mul]
  -- `S h₀ ⊕ S g' = S g_T`
  have hsum : Ideal.span {h₀} ⊔ Ideal.span {g'} = Ideal.span {DartLean.PInjCS.eT e T} := by
    apply le_antisymm
    · refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ((hmemT h₀).mpr ?_))
        ((Ideal.span_singleton_le_iff_mem _).mpr ((hmemT g').mpr ?_))
      · rw [hh₀, add_mul, e_mul_gT hco, ite_eq_left hkT, ← hψg', mul_assoc,
          gT_mul_gT hco (Finset.erase_subset k T)]
      · exact gT_mul_gT hco (Finset.erase_subset k T)
    · rw [Ideal.span_singleton_le_iff_mem, gT_erase (e := e) hkT, ← hT', ← hg']
      have : e k + g' = h₀ + (1 - ψ) * g' := by
        rw [hh₀, sub_mul, one_mul, hψg']; abel
      rw [this]
      exact Submodule.add_mem_sup (Ideal.mem_span_singleton_self _)
        (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  refine ⟨Ideal.span {h₀} ⊔ D₁, D₁', ?_, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro z hz
    obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.mp hz
    obtain ⟨a, ha, d, hd, rfl⟩ := Submodule.mem_sup.mp hz1
    have had : a = (a + d) - d := by abel
    have ha0 : a = 0 := hdisj a ha (by
      rw [had]; exact Submodule.sub_mem _ (hD₁'le hz2) (hD₁le hd))
    subst ha0
    rw [zero_add] at hz2 ⊢
    have : d ∈ D₁ ⊓ D₁' := Submodule.mem_inf.mpr ⟨hd, hz2⟩
    rw [hD₁inf] at this
    exact this
  · rw [sup_assoc, hD₁sup, hsum]
  · -- essentiality
    have hess₀ : IsEssentialIn (Ideal.span {u}) (Ideal.span {h₀}) := by
      refine ⟨(Ideal.span_singleton_le_iff_mem _).mpr huh₀, fun K hK hK0 hcon => ?_⟩
      obtain ⟨z, hzK, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
      have hzh := (hmemh₀ z).mp (hK hzK)
      have hz : z = z * e k * h₀ := by rw [mul_assoc, hekh₀, hzh]
      have hzek : z * e k * e k = z * e k := by rw [mul_assoc, (hco.idem k).eq]
      rcases hcu k _ _ hzek hwe with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hmem : z ∈ Ideal.span {u} ⊓ K := Submodule.mem_inf.mpr
          ⟨Ideal.mem_span_singleton'.mpr ⟨t, by rw [hz, ht, mul_assoc, hwh₀]⟩, hzK⟩
        rw [hcon] at hmem
        exact hz0 hmem
      · have hmem : u ∈ Ideal.span {u} ⊓ K := Submodule.mem_inf.mpr
          ⟨Ideal.mem_span_singleton_self u, by
            rw [← hwh₀, ht, mul_assoc, ← hz]; exact K.smul_mem t hzK⟩
        rw [hcon] at hmem
        exact hu0 hmem
    have hdisj' : Disjoint (Ideal.span {h₀}) D₁ := by
      rw [disjoint_iff, eq_bot_iff]
      intro z hz
      exact hdisj z (Submodule.mem_inf.mp hz).1 (hD₁le (Submodule.mem_inf.mp hz).2)
    have hX := hess₀.sup_disjoint hD₁ess hdisj'
    refine hX.mono_left (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr huI) inf_le_left) ?_
    intro z hz
    obtain ⟨s, hs⟩ := hsplit z hz
    have : z = s * u + (z - s * u) := by abel
    rw [this]
    refine Submodule.add_mem_sup (Ideal.mul_mem_left _ _ huh₀) (hD₁ess.le ?_)
    refine (hmemI₁ _).mpr ⟨Submodule.sub_mem _ hz (I.smul_mem s huI), ?_⟩
    rw [sub_mul, hs, mul_assoc, ← hw, sub_self]

end Main

/-- **Nakayama rings are CS.**  A left Artinian ring with a complete family of orthogonal
idempotents whose rows and columns are all uniserial is left CS. -/
theorem isCSRing_of_fam [IsArtinianRing S] {ι : Type*} [Fintype ι] {e : ι → S}
    (h : SerialOre.Fam e) : IsCSRing S := by
  classical
  intro N
  obtain ⟨D, D', hinf, hsup, hess⟩ := main h.coi h.cu h.ru N Finset.univ (by
    rw [gT_univ h.coi, Ideal.span_singleton_one]; exact le_top)
  rw [gT_univ h.coi, Ideal.span_singleton_one] at hsup
  exact ⟨D, ⟨D', ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩⟩, hess⟩

/-- **Artinian (L) ∧ serial (L) ∧ serial (R) ⟹ CS (L).** -/
theorem P_110_left_of_serial [IsArtinianRing S] (h77l : P_77.left S) (h77r : P_77.right S) :
    P_110.left S := by
  obtain ⟨κ, _, e, h⟩ := SerialOre.exists_fam h77l h77r
  exact fun I _ => isCSRing_of_fam h I

end NakayamaCS

end DartLean
