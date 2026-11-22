module

public import DartLean.Slop.Socle.MaxRingSemiArtinian
public import DartLean.Slop.PI.PIVRing
public import DartLean.Slop.Socle.SemiArtinianSquareZero
public import DartLean.Slop.RingTheorems.T_147
public import DartLean.Slop.RingTheorems.T_177
public import DartLean.Slop.RingTheorems.T_178
public import DartLean.Slop.RingTheorems.T_100875


@[expose] public section

universe u

namespace DartLean

/-! # `T_100876` — symmetric ∧ semi-Artinian (left) ⟹ semi-Artinian (right)

**Proof** (own argument).
Let `R` be symmetric and left semi-Artinian, `J = J(R)`.

1. *`J` is T-nilpotent on both sides.*  Left semi-Artinian gives right T-nilpotence (`T_555_mirror`,
   the socle argument), and Lambek's permutation lemma turns it into left T-nilpotence
   (`T_100875_mirror`).
2. *`R ⧸ J` is reduced.*  Symmetric ⟹ reversible ⟹ 2-primal ⟹ NI (`T_178`, `T_177`, `T_147`), and
   in a left semi-Artinian NI ring `J` is the set of nilpotents
   (`MaxRingSA.reducedModJ_of_P_33_of_P_177_left`).
3. *A reduced left semi-Artinian ring is strongly regular*
   (`SymmetricSA.isVonNeumannRegular_of_reduced_of_P_177_left`).  Loewy induction
   (`semiArtinian_induction`) on "`R ⧸ I` is reduced and every element of `I` is regular": one
   layer up from `I` is the preimage of the socle of the reduced ring `A = R ⧸ I`.  Its elements are
   regular (Brauer, `exists_mul_mul_self_of_mem_socle`, then Goodearl's lift), and `A ⧸ Soc A` is
   again reduced: if `y² ∈ Soc A` then `y² c y² = y²` for some `c`, and `z = y c y² - y`
   satisfies `y z = 0`, hence `z y = 0` and `z² = 0` in the reduced ring `A`, so
   `y = (y c) y² ∈ Soc A`.
4. *`R ⧸ J` is right semi-Artinian*: a regular ring has all factor rings semiprime, and then left
   and right semi-Artinian agree (`PIVRing.P_177_right_of_factorSemiprime_of_P_177_left`).
5. *Lift along `J`* (`SymmetricSA.P_177_right_of_tNilpotent`): for a proper right ideal `N`, the left
   T-nilpotence of `J` produces `i ∉ N` with `i J ⊆ N` (otherwise `1, j₀, j₀ j₁, …` would all avoid
   `N`); the colon ideal `(N : i)` contains `J`, so a minimal cover of it from `R ⧸ J` transports to
   a minimal cover `N + M' i` of `N` (the square-zero argument of
   `SemiArtinianSqZero.P_177_left_of_sqZero`, with this choice of `i`).

`symmetric` is used twice (orientation of T-nilpotence and `J = Nil(R)`).
-/

namespace SymmetricSA

open MulOpposite

variable {R S : Type u} [Ring R] [Ring S]

/-- **Left semi-Artinian lifts along a surjection whose kernel is T-nilpotent in reverse order**
(every sequence `g` in the kernel has some `g n ⋯ g 0 = 0`). -/
theorem P_177_left_of_tNilpotent (f : R →+* S) (hf : Function.Surjective f)
    (hK : ∀ g : ℕ → R, (∀ i, f (g i) = 0) →
      ∃ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => g i)).reverse.prod = 0)
    (hS : P_177.left S) : P_177.left R := by
  intro N hN
  by_cases hker : ∀ a, f a = 0 → a ∈ N
  · exact SemiArtinianSqZero.exists_of_ker_le f hf hS N hN hker
  -- an element `i ∉ N` killed into `N` by the kernel
  obtain ⟨i, hiN, hKi⟩ : ∃ i, i ∉ N ∧ ∀ a, f a = 0 → a * i ∈ N := by
    by_contra hcon
    push Not at hcon
    choose! k hk0 hkN using hcon
    let x : ℕ → R := fun n => Nat.rec (1 : R) (fun _ p => k p * p) n
    have hxs : ∀ m, x (m + 1) = k (x m) * x m := fun _ => rfl
    have hxN : ∀ m, x m ∉ N := by
      intro m
      induction m with
      | zero => exact fun h => hN ((Ideal.eq_top_iff_one N).mpr h)
      | succ m ih => rw [hxs]; exact hkN _ ih
    obtain ⟨n, hn⟩ := hK (fun m => k (x m)) (fun m => hk0 _ (hxN m))
    have hprod : ∀ m : ℕ,
        x (m + 1) = (List.ofFn (fun j : Fin (m + 1) => k (x j))).reverse.prod := by
      intro m
      induction m with
      | zero => simp [x]
      | succ m ih =>
        rw [hxs (m + 1), List.ofFn_succ_last, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.prod_cons]
        simp only [Fin.val_last, Fin.val_castSucc]
        rw [← ih]
    exact hxN (n + 1) (by rw [hprod n, hn]; exact N.zero_mem)
  -- the colon ideal `C = {r | r i ∈ N}` contains the kernel
  set C : Ideal R := Submodule.comap (LinearMap.mulRight R i) N with hC
  have hmemC : ∀ r, r ∈ C ↔ r * i ∈ N := fun r => Iff.rfl
  have hCker : ∀ a, f a = 0 → a ∈ C := fun a ha => (hmemC a).mpr (hKi a ha)
  have hCtop : C ≠ ⊤ := by
    intro h
    apply hiN
    have : (1 : R) ∈ C := h ▸ Submodule.mem_top
    simpa [hmemC] using this
  obtain ⟨M', hCM', hM'C, hmin⟩ := SemiArtinianSqZero.exists_of_ker_le f hf hS C hCtop hCker
  set M : Ideal R := N ⊔ Submodule.map (LinearMap.mulRight R i) M' with hM
  have hmemM : ∀ z, z ∈ M ↔ ∃ n ∈ N, ∃ m ∈ M', n + m * i = z := by
    intro z
    rw [hM, Submodule.mem_sup]
    constructor
    · rintro ⟨n, hn, k, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨n, hn, m, hm, rfl⟩
    · rintro ⟨n, hn, m, hm, rfl⟩
      exact ⟨n, hn, m * i, ⟨m, hm, rfl⟩, rfl⟩
  refine ⟨M, le_sup_left, ?_, ?_⟩
  · intro h
    apply hM'C
    refine le_antisymm (fun m hm => ?_) hCM'
    rw [hmemC, ← h, hmemM]
    exact ⟨0, N.zero_mem, m, hm, zero_add _⟩
  · intro X hNX hXM
    set P : Ideal R := Submodule.comap (LinearMap.mulRight R i) X with hP
    have hmemP : ∀ r, r ∈ P ↔ r * i ∈ X := fun r => Iff.rfl
    have hCP : C ≤ P := fun r hr => hNX hr
    have hPM' : P ≤ M' := by
      intro r hr
      obtain ⟨n, hn, m, hm, hnm⟩ := (hmemM _).mp (hXM ((hmemP r).mp hr))
      have hrm : r - m ∈ C := by
        rw [hmemC, sub_mul, ← hnm, add_sub_cancel_right]
        exact hn
      simpa using M'.add_mem (hCM' hrm) hm
    rcases hmin P hCP hPM' with h | h
    · left
      refine le_antisymm (fun z hz => ?_) hNX
      obtain ⟨n, hn, m, hm, rfl⟩ := (hmemM z).mp (hXM hz)
      have hmX : m * i ∈ X := by
        have := X.sub_mem hz (hNX hn)
        simpa using this
      have hmC : m ∈ C := h ▸ (hmemP m).mpr hmX
      exact N.add_mem hn ((hmemC m).mp hmC)
    · right
      refine le_antisymm hXM (fun z hz => ?_)
      obtain ⟨n, hn, m, hm, rfl⟩ := (hmemM z).mp hz
      exact X.add_mem (hNX hn) ((hmemP m).mp (h ▸ hm))

/-- **Right semi-Artinian lifts along a surjection whose kernel is left T-nilpotent** (every
sequence `g` in the kernel has some `g 0 ⋯ g n = 0`). -/
theorem P_177_right_of_tNilpotent (f : R →+* S) (hf : Function.Surjective f)
    (hK : ∀ g : ℕ → R, (∀ i, f (g i) = 0) →
      ∃ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => g i)).prod = 0)
    (hS : P_177.right S) : P_177.right R := by
  refine P_177_left_of_tNilpotent (RingHom.op f)
    (fun s => ⟨op (hf s.unop).choose, by simp [(hf s.unop).choose_spec]⟩) (fun g hg => ?_) hS
  obtain ⟨n, hn⟩ := hK (fun i => unop (g i)) (fun i => by
    have := congrArg unop (hg i)
    simpa using this)
  refine ⟨n, unop_injective ?_⟩
  rw [unop_list_prod, List.map_reverse, List.reverse_reverse, List.map_ofFn, unop_zero]
  exact hn

/-- **A reduced left semi-Artinian ring is (strongly) von Neumann regular.**  Loewy induction on
"`R ⧸ I` is reduced and every element of `I` is regular". -/
theorem isVonNeumannRegular_of_reduced_of_P_177_left (hred : ∀ a : R, a * a = 0 → a = 0)
    (hsa : P_177.left R) : IsVonNeumannRegular R := by
  have key : (∀ z ∈ (⊤ : Ideal R), ∃ c : R, z * c * z = z) ∧
      ∀ x : R, x * x ∈ (⊤ : Ideal R) → x ∈ (⊤ : Ideal R) := by
    refine semiArtinian_induction
      (fun I => (∀ z ∈ I, ∃ c : R, z * c * z = z) ∧ ∀ x : R, x * x ∈ I → x ∈ I)
      ⟨fun z hz => ⟨0, by simp [(Submodule.mem_bot R).mp hz]⟩,
        fun x hx => (Submodule.mem_bot R).mpr (hred x ((Submodule.mem_bot R).mp hx))⟩
      (fun c hne hdir hc => ⟨fun z hz => ?_, fun x hx => ?_⟩) (fun I hI2 hIC hItop => ?_)
    · obtain ⟨J, hJc, hzJ⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hz
      exact (hc J hJc).2.1 z hzJ
    · obtain ⟨J, hJc, hxJ⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hx
      exact le_sSup hJc ((hc J hJc).2.2 x hxJ)
    · obtain ⟨hIreg, hIred⟩ := hIC
      have _ : I.IsTwoSided := hI2
      set A := R ⧸ I
      set f : R →+* A := Ideal.Quotient.mk I with hf
      have hsurj : Function.Surjective f := Ideal.Quotient.mk_surjective
      have _ : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hItop
      have hsaA : P_177.left A := p177_quotient I hsa
      have hredA : ∀ a : A, a * a = 0 → a = 0 := by
        intro a ha
        obtain ⟨a, rfl⟩ := hsurj a
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at ha
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hIred a ha)
      have hsemiA : ∀ a : A, (∀ r : A, a * r * a = 0) → a = 0 :=
        fun a ha => hredA a (by simpa using ha 1)
      refine ⟨Ideal.comap f (Ring.socle A), ?_, inferInstance, fun z hz => ?_, fun x hx => ?_⟩
      · refine lt_of_le_of_ne (fun x hx => ?_) fun hcon =>
          socle_ne_bot_of_semiArtinian hsaA ?_
        · have hx0 : f x = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hx
          rw [Ideal.mem_comap, hx0]
          exact (Ring.socle A).zero_mem
        · rw [← Ideal.map_comap_of_surjective f hsurj (Ring.socle A), ← hcon, hf,
            Ideal.map_quotient_self]
      · obtain ⟨c', hc'⟩ := exists_mul_mul_self_of_mem_socle hsemiA (Ideal.mem_comap.mp hz)
        obtain ⟨c, rfl⟩ := hsurj c'
        have hu : z - z * c * z ∈ I := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          have : f (z * c * z) = f z := by simpa [map_mul] using hc'
          rw [map_sub, this, sub_self]
        obtain ⟨w, hw⟩ := hIreg _ hu
        refine ⟨c + (1 - c * z) * w * (1 - z * c), ?_⟩
        have expand : z * (c + (1 - c * z) * w * (1 - z * c)) * z
            = z * c * z + (z - z * c * z) * w * (z - z * c * z) := by noncomm_ring
        rw [expand, hw]
        noncomm_ring
      · -- `A ⧸ Soc A` is reduced
        rw [Ideal.mem_comap, map_mul] at hx
        rw [Ideal.mem_comap]
        set y := f x
        obtain ⟨c, hc⟩ := exists_mul_mul_self_of_mem_socle hsemiA hx
        set z := y * c * (y * y) - y with hz
        have hyz : y * z = 0 := by
          rw [hz, mul_sub, show y * (y * c * (y * y)) = y * y * c * (y * y) by noncomm_ring, hc,
            sub_self]
        have hzy : z * y = 0 := hredA _ (by
          rw [show z * y * (z * y) = z * (y * z) * y by noncomm_ring, hyz, mul_zero, zero_mul])
        have hz0 : z = 0 := hredA _ (by
          rw [show z * z = z * y * (c * (y * y)) - z * y by rw [hz]; noncomm_ring, hzy, zero_mul,
            sub_zero])
        have : y = y * c * (y * y) := by rw [hz] at hz0; exact (sub_eq_zero.mp hz0).symm
        rw [this]
        exact (Ring.socle A).mul_mem_left _ hx
  exact fun x => ⟨_, (key.1 x Submodule.mem_top).choose_spec.symm⟩

/-- A von Neumann regular ring has all factor rings semiprime: `a = a y a ∈ I`. -/
theorem factorSemiprime_of_isVonNeumannRegular (h : IsVonNeumannRegular R) :
    FactorSemiprime R := by
  intro I _ a ha
  obtain ⟨y, hy⟩ := h a
  rw [hy]
  exact ha y

/-- **Symmetric ∧ left semi-Artinian ⟹ right semi-Artinian.** -/
theorem P_177_right_of_P_36_of_P_177_left (h : P_36 R) (hsa : P_177.left R) : P_177.right R := by
  have hred : MaxRingSA.ReducedModJ R :=
    MaxRingSA.reducedModJ_of_P_33_of_P_177_left (T_147 (T_177 (T_178 h))) hsa
  have hT : IsReduced (R ⧸ Ring.jacobson R) := MaxRingSA.isReduced_quotient_jacobson_iff.mpr hred
  have hsaT : P_177.left (R ⧸ Ring.jacobson R) := p177_quotient _ hsa
  have hvnr := isVonNeumannRegular_of_reduced_of_P_177_left
    (fun a ha => hT.eq_zero a ⟨2, by rw [sq, ha]⟩) hsaT
  have hTr : P_177.right (R ⧸ Ring.jacobson R) :=
    PIVRing.P_177_right_of_factorSemiprime_of_P_177_left
      (factorSemiprime_of_isVonNeumannRegular hvnr) hsaT
  have h97 : P_97.left R := T_100875_mirror ⟨h, T_555_mirror hsa⟩
  exact P_177_right_of_tNilpotent (Ideal.Quotient.mk (Ring.jacobson R))
    Ideal.Quotient.mk_surjective
    (fun g hg => h97 g fun i => (Ideal.Quotient.eq_zero_iff_mem).mp (hg i)) hTr

end SymmetricSA

variable {R : Type u} [Ring R]

/-- **T_100876** (side codes `0:36 ∧ 2:177 ⟹ 3:177`): *symmetric ∧ left semi-Artinian ⟹ right
semi-Artinian.* -/
@[dart_ring_theorem]
theorem T_100876 : P_36 R ∧ P_177.left R → P_177.right R := fun ⟨h, hsa⟩ =>
  SymmetricSA.P_177_right_of_P_36_of_P_177_left h hsa

/-- Mirror of **T_100876** (`0:36 ∧ 3:177 ⟹ 2:177`), by applying `T_100876` to `Rᵐᵒᵖ`. -/
theorem T_100876_mirror : P_36 R ∧ P_177.right R → P_177.left R := fun ⟨h, hsa⟩ =>
  (RingProperty.left_iff_right_op R).mpr (T_100876 ⟨P_36.symmetric h, hsa⟩)

end DartLean
