module

public import DartLean.Slop.Socle.SplittingSet
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.CSContinuous.CSIsotypicComponentAction

@[expose] public section

universe u

namespace DartLean

/-! # `T_100970` — CS (left) ∧ semi-Artinian (right) ⟹ finite uniform dimension (left)

(The same-side companion `CS (L) ∧ semi-Artinian (L) ⟹ fud (L)` already follows from DaRT's rules.)

Own argument.

**Proof.** A right semi-Artinian ring has no nonempty splitting set (a set of nonzero elements,
each the sum of two orthogonal idempotents of the set: `IsSplittingSet.eq_empty_of_semiArtinian_right`,
`DartLean/Slop/Socle/SplittingSet.lean`). So it suffices that a left CS ring `R` without finite left
uniform dimension has one. Take `T` = the idempotents `g` such that `R g` contains an independent
family `(Nₙ)` of nonzero left ideals; `1 ∈ T`. Split such a `g`: let `A = ⨆ N₂ₙ`, `B = ⨆ N₂ₙ₊₁`
(`A ⊓ B = 0`). CS gives a summand `D = R e` (`e² = e`) in which `A + R(1 - g)` is essential.
Since `1 - g ∈ R e`, `g e = e + g - 1`; put `c = e g` and `d = g - e g`: orthogonal idempotents with
`c + d = g`. Then `A ≤ R c ≤ R e`, and `R c ⊓ B = 0` (a nonzero `z` in it meets `A + R(1 - g)`
essentially, and `z = a + r(1 - g)` with `z, a ∈ R g` gives `z = z g = a ∈ A ⊓ B`). Hence right
multiplication by `d` is injective on `B` (`x d = 0` gives `x = x c ∈ R c ⊓ B`), so `(N₂ₙ)` in `R c`
and `(N₂ₙ₊₁ d)` in `R d` witness `c, d ∈ T`. This inlines the fact that a direct summand of a
CS module is CS (Dung–Huynh–Smith–Wisbauer, *Extending Modules* (1994), Lemma 7.1): applying CS
to `A + R(1 - g)` instead of `A` produces a summand meeting `R g` in a summand of `R g`.
Nontriviality is not used.
-/

namespace CSSemiArtinian

variable {R : Type u} [Ring R]

/-- The idempotents `g` such that `R g` contains an `ℕ`-indexed independent family of nonzero
left ideals. -/
def treeSet (R : Type u) [Ring R] : Set R :=
  {g | g * g = g ∧ ∃ f : ℕ → Submodule R R, (∀ n, f n ≠ ⊥) ∧ iSupIndep f ∧
    ∀ n, f n ≤ Ideal.span {g}}

theorem mul_eq_of_mem_span {x y : R} (hy : y * y = y) (hx : x ∈ Ideal.span {y}) : x * y = x := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [mul_assoc, hy]

/-- In a left CS ring, `treeSet R` is a splitting set. -/
theorem isSplittingSet_treeSet (hcs : P_110.left R) : IsSplittingSet (treeSet R) := by
  rintro g ⟨hgg, f, hf0, hfi, hfg⟩
  refine ⟨fun h0 => hf0 0 (le_bot_iff.mp ?_), ?_⟩
  · have := hfg 0; rwa [h0, Ideal.span_singleton_eq_bot.mpr rfl] at this
  set A : Submodule R R := ⨆ n, f (2 * n) with hA
  set B : Submodule R R := ⨆ n, f (2 * n + 1) with hB
  have hAB : Disjoint A B := by
    have := hfi.disjoint_biSup_biSup (s := Set.range (2 * ·)) (t := Set.range (2 * · + 1))
      (by
        rw [Set.disjoint_left]
        rintro _ ⟨m, rfl⟩ ⟨k, hk⟩
        simp only at hk
        omega)
    refine this.mono ?_ ?_
    · exact iSup_le fun n => le_iSup₂_of_le (f := fun i (_ : i ∈ Set.range (2 * ·)) => f i)
        (2 * n) ⟨n, rfl⟩ le_rfl
    · exact iSup_le fun n => le_iSup₂_of_le (f := fun i (_ : i ∈ Set.range (2 * · + 1)) => f i)
        (2 * n + 1) ⟨n, rfl⟩ le_rfl
  have hAg : A ≤ Ideal.span {g} := iSup_le fun n => hfg _
  have hBg : B ≤ Ideal.span {g} := iSup_le fun n => hfg _
  -- apply CS to `A ⊔ R(1 - g)`
  set K : Submodule R R := A ⊔ Ideal.span {1 - g} with hK
  have hK0 : K ≠ ⊥ := fun h => hf0 0 (le_bot_iff.mp (h ▸ (le_iSup (fun n => f (2 * n)) 0).trans
    le_sup_left))
  obtain ⟨D, ⟨D', hDD'⟩, hKD⟩ := hcs K hK0
  obtain ⟨e, he, rfl⟩ := (P7.isCompl_iff_eq_span D).mp ⟨D', hDD'⟩
  have he' : e * e = e := he.eq
  have h1g : (1 - g) * e = 1 - g :=
    mul_eq_of_mem_span he' (hKD.le (le_sup_right (a := A) (Ideal.mem_span_singleton_self _)))
  have hge : g * e = e + g - 1 := by
    have : e - g * e = 1 - g := by rw [← h1g, sub_mul, one_mul]
    rw [← sub_eq_zero]
    rw [← sub_eq_zero] at this
    rw [← neg_eq_zero, ← this]
    abel
  set c := e * g with hc
  set d := g - e * g with hd
  have hcc : c * c = c := by
    calc e * g * (e * g) = e * (g * e) * g := by simp only [mul_assoc]
      _ = e * g := by rw [hge, mul_sub, mul_add, he', mul_one, sub_mul, add_mul, mul_assoc, hgg]
                      abel
  have hgc : g * c = c := by
    rw [hc, ← mul_assoc, hge, sub_mul, add_mul, hgg, one_mul]; abel
  have hcg : c * g = c := by rw [hc, mul_assoc, hgg]
  have hcd : c * d = 0 := by rw [hd, mul_sub, hcg, ← hc, hcc, sub_self]
  have hdc : d * c = 0 := by rw [hd, sub_mul, hgc, ← hc, hcc, sub_self]
  have hdd : d * d = d := by
    rw [hd, ← hc, mul_sub, sub_mul, sub_mul, hgg, hgc, hcg, hcc]; abel
  have hdg : d * g = d := by rw [hd, sub_mul, hgg, mul_assoc, hgg]
  have hceq : c * e = c := by
    rw [hc, mul_assoc, hge, mul_sub, mul_add, he', mul_one]; abel
  -- `A ≤ R c ≤ R e`
  have hAc : A ≤ Ideal.span {c} := by
    intro x hx
    refine DartLean.KaschCSPI.mul_mem_span_of_mul_eq ?_
    have hxe : x * e = x := mul_eq_of_mem_span he' (hKD.le (le_sup_left (b := Ideal.span {1 - g}) hx))
    rw [hc, ← mul_assoc, hxe, mul_eq_of_mem_span hgg (hAg hx)]
  have hcD : Ideal.span {c} ≤ Ideal.span {e} := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact DartLean.KaschCSPI.mul_mem_span_of_mul_eq hceq
  -- `R c ⊓ B = 0`
  have hcB : Ideal.span {c} ⊓ B = ⊥ := by
    by_contra hne
    have := hKD.2 _ (inf_le_left.trans hcD) hne
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    obtain ⟨hzK, -, hzB⟩ := hz
    obtain ⟨a, ha, y, hy, rfl⟩ := Submodule.mem_sup.mp hzK
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    have hzg := mul_eq_of_mem_span hgg (hBg hzB)
    rw [add_mul, mul_eq_of_mem_span hgg (hAg ha), mul_assoc, sub_mul, one_mul, hgg, sub_self,
      mul_zero, add_zero] at hzg
    have : a + r * (1 - g) ∈ A ⊓ B := ⟨hzg ▸ ha, hzB⟩
    rw [hAB.eq_bot] at this
    exact hz0 this
  have hinj : ∀ x ∈ B, x * d = 0 → x = 0 := by
    intro x hx hxd
    have hx' : x * c = x := by
      have h := mul_eq_of_mem_span hgg (hBg hx)
      rw [show g = c + d by rw [hd]; abel, mul_add, hxd, add_zero] at h
      exact h
    have : x ∈ Ideal.span {c} ⊓ B := ⟨DartLean.KaschCSPI.mul_mem_span_of_mul_eq hx', hx⟩
    rw [hcB] at this
    exact this
  set φ : R →ₗ[R] R := LinearMap.toSpanSingleton R R d
  have hφ : ∀ x, φ x = x * d := fun x => rfl
  refine ⟨c, ⟨hcc, fun n => f (2 * n), fun n => hf0 _,
    hfi.comp (fun a b (h : 2 * a = 2 * b) => by omega),
    fun n => (le_iSup (fun n => f (2 * n)) n).trans hAc⟩, d,
    ⟨hdd, fun n => (f (2 * n + 1)).map φ, ?_, ?_, ?_⟩, hcc, hdd, hcd, hdc, by rw [hd]; abel⟩
  · intro n h0
    simp only at h0
    apply hf0 (2 * n + 1)
    rw [eq_bot_iff]
    intro x hx
    have hxB : x ∈ B := (le_iSup (fun n => f (2 * n + 1)) n) hx
    have : φ x ∈ (f (2 * n + 1)).map φ := Submodule.mem_map_of_mem hx
    rw [h0, Submodule.mem_bot, hφ] at this
    exact (Submodule.mem_bot R).mpr (hinj x hxB this)
  · rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    intro y hy hy'
    obtain ⟨x, hx, rfl⟩ := hy
    have hsup : (⨆ (j) (_ : j ≠ i), (f (2 * j + 1)).map φ)
        = (⨆ (j) (_ : j ≠ i), f (2 * j + 1)).map φ := by
      simp only [Submodule.map_iSup]
    rw [hsup] at hy'
    obtain ⟨x', hx', hxx'⟩ := hy'
    have hdisj := (hfi.comp (f := fun n => 2 * n + 1) (fun a b h => by simp only at h; omega)) i
    simp only [Function.comp_apply] at hdisj
    have hxB : x ∈ B := (le_iSup (fun n => f (2 * n + 1)) i) hx
    have hx'B : x' ∈ B := (iSup₂_le fun j _ => le_iSup (fun n => f (2 * n + 1)) j) hx'
    have hdiff : x' - x = 0 := hinj _ (sub_mem hx'B hxB) (by
      rw [sub_mul, ← hφ, ← hφ, hxx', sub_self])
    have hxx : x' = x := sub_eq_zero.mp hdiff
    have : x ∈ f (2 * i + 1) ⊓ ⨆ (j) (_ : j ≠ i), f (2 * j + 1) := ⟨hx, hxx ▸ hx'⟩
    rw [hdisj.eq_bot] at this
    rw [(Submodule.mem_bot R).mp this, map_zero]
  · intro n
    rintro _ ⟨x, -, rfl⟩
    exact DartLean.KaschCSPI.mul_mem_span_of_mul_eq (by rw [hφ, mul_assoc, hdd])

end CSSemiArtinian

/-- **`T_100970`**: a left CS, right semi-Artinian ring has finite left uniform dimension. -/
@[dart_ring_theorem]
theorem T_100970 {R : Type u} [Ring R] : P_110.left R ∧ P_177.right R → P_85.left R := by
  rintro ⟨hcs, hsa⟩ hf
  have hT := CSSemiArtinian.isSplittingSet_treeSet hcs
  have h1 : (1 : R) ∈ CSSemiArtinian.treeSet R := by
    obtain ⟨f, hf0, hfi⟩ := hf
    exact ⟨one_mul 1, f, hf0, hfi, fun n => by simp⟩
  have := hT.eq_empty_of_semiArtinian_right hsa
  rw [this] at h1
  exact h1

/-- **Mirror of `T_100970`**: a right CS, left semi-Artinian ring has finite right uniform
dimension. -/
theorem T_100970_mirror {R : Type u} [Ring R] :
    P_110.right R ∧ P_177.left R → P_85.right R := by
  rintro ⟨hcs, hsa⟩
  exact T_100970 (R := Rᵐᵒᵖ) ⟨hcs, (RingProperty.left_iff_right_op R).mp hsa⟩

end DartLean
