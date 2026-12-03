import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Algebra.Polynomial.BigOperators

/-! ## Base -/
namespace MO518117

abbrev Bit := ZMod 2

def seq (m a b : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => b
  | n + 2 => (seq m a b n - (seq m a b (n+1))^2) % m

def bit (m a b : ℤ) (n : ℕ) : Bit := seq m a b n

theorem parity_recurrence {m a b : ℤ} (hm : (2 : ℤ) ∣ m) (n : ℕ) :
    bit m a b (n+2) = bit m a b n + bit m a b (n+1) := by
  have charTwo : ∀ u v : Bit, u - v ^ 2 = u + v := by decide
  have hcast (v : ℤ) : ((v % m : ℤ) : Bit) = (v : Bit) := by
    calc
      ((v % m : ℤ) : Bit) = (((v % m) % (2 : ℤ) : ℤ) : Bit) :=
        (ZMod.intCast_mod (v % m) 2).symm
      _ = ((v % (2 : ℤ) : ℤ) : Bit) :=
        congrArg (fun r : ℤ => (r : Bit)) (Int.emod_emod_of_dvd v hm)
      _ = (v : Bit) := ZMod.intCast_mod v 2
  unfold bit
  rw [seq, hcast]
  push_cast
  exact charTwo _ _

theorem period_three {m a b : ℤ} (hm : (2 : ℤ) ∣ m) (n : ℕ) :
    bit m a b (n+3) = bit m a b n := by
  change bit m a b ((n+1)+2) = bit m a b n
  rw [parity_recurrence hm (n+1), parity_recurrence hm n, add_left_comm]
  have h : ∀ x : Bit, x + x = 0 := by decide
  rw [h, add_zero]

def parityBlock (m a b : ℤ) (i : Fin 4) (j : Fin 5) : Bit :=
  bit m a b (5 * i.val + j.val)

theorem coincident_rows {m a b : ℤ} (hm : (2 : ℤ) ∣ m) (j : Fin 5) :
    parityBlock m a b 3 j = parityBlock m a b 0 j := by
  have h3 : (3 : Fin 4).val = 3 := by decide
  have h0 : (0 : Fin 4).val = 0 := by decide
  simp only [parityBlock, h3, h0, Nat.mul_zero, zero_add, show 5 * 3 = 15 by decide]
  have he : 15+j.val = (((((j.val+3)+3)+3)+3)+3) := by omega
  rw [he, period_three hm, period_three hm, period_three hm, period_three hm, period_three hm]

def parityWord (m a b : ℤ) (u : Fin 4 → Bit) (j : Fin 5) : Bit :=
  ∑ i : Fin 4, u i * parityBlock m a b i j

def weight (m a b : ℤ) (u : Fin 4 → Bit) : ℕ :=
  (∑ i : Fin 4, if u i = 0 then 0 else 1) +
  (∑ j : Fin 5, if parityWord m a b u j = 0 then 0 else 1)

theorem even_has_weight_two {m a b : ℤ} (hm : (2 : ℤ) ∣ m) :
    weight m a b ![1,0,0,1] = 2 := by
  have h (j : Fin 5) : parityWord m a b ![1,0,0,1] j = 0 := by
    unfold parityWord
    simp [Fin.sum_univ_succ, coincident_rows hm, show ∀ x : Bit, x + x = 0 by decide]
  rw [weight]
  simp [h, Fin.sum_univ_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eleven_lower :
    ∀ a b c d : Bit, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) →
      4 ≤ weight 11 5 0 ![a,b,c,d] := by decide

set_option maxRecDepth 100000 in
theorem eleven_attained : weight 11 5 0 ![1,0,0,0] = 4 := by decide

/-- Scale the successful seeds along an infinite progression of odd moduli. -/
theorem seq_scaled (t : ℤ) (ht : 0 ≤ t) : ∀ n : ℕ,
    seq ((22*t+1)*11) ((22*t+1)*5) 0 n =
      (22*t+1) * seq 11 5 0 n
  | 0 => rfl
  | 1 => by simp [seq]
  | n + 2 => by
    rw [seq, seq_scaled t ht n, seq_scaled t ht (n+1)]
    let k : ℤ := 22*t+1
    have hk : 0 < k := by dsimp [k]; omega
    have hmod : k ≡ 1 [ZMOD 11] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-2*t, by dsimp [k]; ring⟩
    change (k * seq 11 5 0 n - (k * seq 11 5 0 (n+1))^2) % (k*11) =
      k * seq 11 5 0 (n+2)
    calc
      _ = (k * (seq 11 5 0 n - k * seq 11 5 0 (n+1)^2)) % (k*11) := by
        congr 1; ring
      _ = k * ((seq 11 5 0 n - k * seq 11 5 0 (n+1)^2) % 11) :=
        Int.mul_emod_mul_of_pos _ _ hk
      _ = k * ((seq 11 5 0 n - seq 11 5 0 (n+1)^2) % 11) := by
        simpa only [one_mul] using congrArg (k * ·)
          ((Int.ModEq.refl (seq 11 5 0 n)).sub
            (hmod.mul (Int.ModEq.refl (seq 11 5 0 (n+1)^2)))).eq
      _ = _ := by rw [seq]

theorem scaled_weights (t : ℤ) (ht : 0 ≤ t) (u : Fin 4 → Bit) :
    weight ((22*t+1)*11) ((22*t+1)*5) 0 u = weight 11 5 0 u := by
  have h (n : ℕ) : bit ((22*t+1)*11) ((22*t+1)*5) 0 n = bit 11 5 0 n := by
    unfold bit
    rw [seq_scaled t ht]
    push_cast
    rw [show (22 : Bit) = 0 by decide, zero_mul, zero_add, one_mul]
  simp only [weight, parityWord, parityBlock, h]

#print axioms scaled_weights

#print axioms even_has_weight_two
#print axioms eleven_lower
#print axioms eleven_attained

end MO518117

namespace MO518117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem seventeen_fails :
    ∀ a b : Fin 17, ∃ u : Fin 4 → Bit,
      (∃ i, u i ≠ 0) ∧ weight 17 (a.val : ℤ) (b.val : ℤ) u < 4 := by decide
#print axioms seventeen_fails
end MO518117

/-! ## OddBridge -/
namespace MO518117

/-- Multiplication by 2 modulo an odd modulus sends the lower half
to even representatives and the upper half to odd representatives. -/
theorem odd_representative_iff_upper_half (m y : ℤ)
    (hm : m % 2 = 1) (hy0 : 0 ≤ y) (hym : y < m) :
    (2 * y % m) % 2 = 1 ↔ m ≤ 2 * y := by
  by_cases h : 2 * y < m
  · rw [Int.emod_eq_of_lt (by omega) h]
    omega
  · have hy : 0 ≤ 2 * y - m := by omega
    have hlt : 2 * y - m < m := by omega
    have he : (2 * y) % m = 2 * y - m := by
      calc
        (2 * y) % m = ((2 * y - m) + m) % m := by congr 1; omega
        _ = (2 * y - m) % m := by simp
        _ = 2 * y - m := Int.emod_eq_of_lt hy hlt
    rw [he]
    omega

#print axioms odd_representative_iff_upper_half

end MO518117

/-! ## Orbit -/
namespace MO518117
open Polynomial Finset

/-- Integer polynomial orbit for the transformed recurrence, with first seed zero. -/
noncomputable def orbit : ℕ → ℤ[X]
  | 0 => 0
  | 1 => X
  | n+2 => orbit n - C 2 * orbit (n+1)^2

theorem orbit_degree_step (n : ℕ) :
    (orbit n).natDegree < (orbit (n+1)).natDegree := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    have hpos : 0 < (orbit (n+1)).natDegree := lt_of_le_of_lt (Nat.zero_le _) ih
    have hd : (C (2 : ℤ) * orbit (n+1)^2).natDegree =
        2 * (orbit (n+1)).natDegree := by
      rw [natDegree_C_mul (by decide), natDegree_pow]
    change (orbit (n+1)).natDegree < (orbit (n+2)).natDegree
    rw [orbit, natDegree_sub_eq_right_of_natDegree_lt (by rw [hd]; omega), hd]
    omega

theorem orbit_degree_mono : StrictMono (fun n => (orbit n).natDegree) :=
  strictMono_nat_of_lt_succ orbit_degree_step

theorem orbit_val_mod (m t : ℤ) (n : ℕ) :
    seq m 0 ((2*t) % m) n = (2 * (orbit n).eval t) % m := by
  induction n using Nat.twoStepInduction with
  | zero => simp [seq, orbit]
  | one => simp [seq, orbit]
  | more n ih0 ih1 =>
    rw [seq, ih0, ih1, orbit, eval_sub, eval_mul, eval_C, eval_pow]
    have hm (z : ℤ) : z % m ≡ z [ZMOD m] := by simp [Int.ModEq]
    have h := (hm (2 * (orbit n).eval t)).sub
      ((hm (2 * (orbit (n+1)).eval t)).pow 2)
    refine h.eq.trans ?_
    congr 1
    ring

def goodMask : Fin 20 → Bit :=
  ![0,1,1,0,1, 1,1,0,0,1, 1,1,0,1,0, 1,0,1,1,0]

def maskWeight (u : Fin 4 → Bit) : ℕ :=
  (∑ i : Fin 4, if u i = 0 then 0 else 1) +
  (∑ j : Fin 5, if (∑ i : Fin 4,
      u i * goodMask ⟨5*i.val+j.val, by omega⟩) = 0 then 0 else 1)

theorem goodMask_lower :
    ∀ u : Fin 4 → Bit, (∃ i, u i ≠ 0) → 4 ≤ maskWeight u := by decide

theorem goodMask_attained : maskWeight ![1,0,0,0] = 4 := by decide

theorem goodMask_weight {m t : ℤ}
    (h : ∀ i : Fin 20, bit m 0 ((2*t) % m) i.val = goodMask i)
    (u : Fin 4 → Bit) : weight m 0 ((2*t) % m) u = maskWeight u := by
  unfold weight maskWeight
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold parityWord parityBlock
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [h ⟨5*i.val+j.val, by omega⟩]

theorem mod_half_builds_mask {m t : ℤ} (hmpos : 0 < m) (hm : m % 2 = 1)
    (h : ∀ i : Fin 20, goodMask i = 1 ↔ m ≤ 2 * ((orbit i.val).eval t % m)) :
    ∀ i : Fin 20, bit m 0 ((2*t) % m) i.val = goodMask i := by
  intro i
  have h1 := odd_representative_iff_upper_half m ((orbit i.val).eval t % m) hm
    (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hmpos)
  have h2 : (2 * ((orbit i.val).eval t)) % m =
      (2 * ((orbit i.val).eval t % m)) % m := by
    have he : (orbit i.val).eval t ≡ (orbit i.val).eval t % m [ZMOD m] := by
      simp [Int.ModEq]
    exact (he.mul_left 2).eq
  unfold bit
  rw [orbit_val_mod, h2]
  have hc (v : ℤ) : ((v : ℤ) : Bit) = 1 ↔ v % 2 = 1 := by
    rw [← ZMod.intCast_mod v 2]
    let w := v % 2
    have hw : w = 0 ∨ w = 1 := by dsimp [w]; omega
    rcases hw with hw|hw <;> change ((w : ℤ) : Bit) = 1 ↔ w = 1 <;> simp [hw]
  have same := (hc ((2 * ((orbit i.val).eval t % m)) % m)).trans (h1.trans (h i).symm)
  have bitUnique : ∀ a b : Bit, (a = 1 ↔ b = 1) → a = b := by decide
  exact bitUnique _ _ same

end MO518117

/-! ## Weyl -/
namespace MO518117
open Polynomial Finset Filter
open scoped BigOperators Topology ComplexConjugate

noncomputable def diffPoly (p : ℤ[X]) (h : ℤ) : ℤ[X] := p.taylor h - p

theorem diffPoly_degree (p : ℤ[X]) (hd : 0 < p.natDegree) (h : ℤ) (hh : h ≠ 0) :
    (diffPoly p h).natDegree = p.natDegree - 1 := by
  let n := p.natDegree - 1
  have hn : n + 1 = p.natDegree := by dsimp [n]; omega
  change (diffPoly p h).natDegree = n
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases he : j = p.natDegree
    · simp [diffPoly, he]
    · have hj' : p.natDegree < j := by omega
      rw [diffPoly, coeff_sub, coeff_eq_zero_of_natDegree_lt (by simpa using hj'),
        coeff_eq_zero_of_natDegree_lt hj', sub_zero]
  · apply le_natDegree_of_ne_zero
    have hp : p.leadingCoeff ≠ 0 := by
      intro hz
      have := leadingCoeff_eq_zero.mp hz
      subst p
      simp at hd
    have hq : (p.hasseDeriv n).natDegree ≤ 1 := by
      apply (natDegree_hasseDeriv_le _ _).trans
      omega
    have repr : p.hasseDeriv n =
        C ((p.hasseDeriv n).coeff 0) + C ((p.hasseDeriv n).coeff 1) * X := by
      rw [add_comm]
      exact eq_X_add_C_of_natDegree_le_one hq
    have hc : (p.hasseDeriv n).coeff 1 = (p.natDegree : ℤ) * p.leadingCoeff := by
      rw [hasseDeriv_coeff, add_comm 1 n, hn, coeff_natDegree,
        ← hn, Nat.choose_succ_self_right]
    rw [diffPoly, coeff_sub, taylor_coeff, repr, eval_add, eval_mul, eval_C, eval_C,
      eval_X, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul, hc]
    ring_nf
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hd)) hp) hh

noncomputable def phase {m : ℕ} [NeZero m] (p : ℤ[X]) (x : ZMod m) : ℂ :=
  ZMod.stdAddChar (p.eval₂ (Int.castRingHom (ZMod m)) x)

theorem norm_phase {m : ℕ} [NeZero m] (p : ℤ[X]) (x : ZMod m) :
    ‖phase p x‖ = 1 := by
  simp only [phase, ZMod.stdAddChar_apply, Circle.norm_coe]

theorem phase_diff {m : ℕ} [NeZero m] (p : ℤ[X]) (x : ZMod m) (h : ℤ) :
    phase (diffPoly p h) x = phase p (x + (h : ZMod m)) * conj (phase p x) := by
  simp only [phase, diffPoly, taylor_apply, eval₂_sub, eval₂_comp, eval₂_add, eval₂_X,
    eval₂_C, AddChar.map_sub_eq_div]
  rw [div_eq_mul_inv]
  congr 1
  apply inv_eq_of_mul_eq_one_left
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change ((‖phase p x‖ ^ 2 : ℝ) : ℂ) = 1
  rw [norm_phase]
  norm_num

noncomputable def av (m : ℕ) (p : ℤ[X]) : ℂ :=
  if hm : m = 0 then 0 else
  letI : NeZero m := ⟨hm⟩
  𝔼 x : ZMod m, phase p x

theorem av_eq {m : ℕ} [NeZero m] (p : ℤ[X]) :
    av m p = 𝔼 x : ZMod m, phase p x := by
  simp [av, NeZero.ne m]


theorem expect_normSq {A : Type*} [Fintype A] [Nonempty A] (v : A → ℂ) :
    Complex.normSq (𝔼 a, v a) ≤ 𝔼 a, Complex.normSq (v a) := by
  simp only [Complex.normSq_eq_norm_sq]
  have h := RCLike.norm_expect_le (K := ℂ) (s := (univ : Finset A)) (f := v)
  have hs := Finset.expect_mul_sq_le_sq_mul_sq (univ : Finset A) (fun a => ‖v a‖)
    (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Fintype.expect_const] at hs
  calc
    ‖𝔼 a, v a‖ ^ 2 ≤ (𝔼 a, ‖v a‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h _
    _ ≤ _ := hs

theorem expect_translate {G : Type*} [Fintype G] [AddGroup G] (v : G → ℂ) (h : G) :
    (𝔼 x, v (x+h)) = 𝔼 x, v x := by
  simp only [Fintype.expect_eq_sum_div_card]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight h) _ _ (fun x => rfl)

theorem corr_bound {G : Type*} [Fintype G] [AddGroup G]
    (v : G → ℂ) (H : ℕ) (hH : 0 < H) (shift : Fin H → G)
    (hv : ∀ x, ‖v x‖ = 1) (ε : ℝ) (hε : 0 ≤ ε)
    (hc : ∀ i j, i ≠ j →
      ‖𝔼 x, v (x + shift i) * conj (v (x + shift j))‖ ≤ ε) :
    Complex.normSq (𝔼 x, v x) ≤ (H : ℝ)⁻¹ + ε := by
  letI : Nonempty (Fin H) := ⟨⟨0,hH⟩⟩
  let w (x : G) (i : Fin H) := v (x+shift i)
  have hcomm : (𝔼 x, 𝔼 i, w x i) = 𝔼 x, v x := by
    rw [Finset.expect_comm]
    simp only [w, expect_translate, Fintype.expect_const]
  have expand (x : G) :
      Complex.normSq (𝔼 i, w x i) =
        𝔼 i, 𝔼 j, (w x i * conj (w x j)).re := by
    have hconj : conj (𝔼 i, w x i) = 𝔼 i, conj (w x i) := by
      simp [Fintype.expect_eq_sum_div_card, map_div₀, map_sum]
    have hre (g : Fin H → ℂ) : (𝔼 i, g i).re = 𝔼 i, (g i).re := by
      simp only [Finset.expect, Complex.re_nnqsmul, Complex.re_sum]
    have hprod := congrArg Complex.re (Complex.mul_conj (𝔼 i, w x i))
    rw [hconj, Fintype.expect_mul_expect] at hprod
    simpa only [Complex.ofReal_re, hre] using hprod.symm
  rw [← hcomm]
  refine (expect_normSq _).trans ?_
  simp_rw [expand]
  unfold w
  rw [Finset.expect_comm]
  refine (Finset.expect_le_expect (g := fun _ : Fin H => (H : ℝ)⁻¹ + ε) ?_).trans_eq (Fintype.expect_const _)
  intro i _
  rw [Finset.expect_comm]
  have diag (j : Fin H) :
      (𝔼 x : G, (v (x + shift i) * conj (v (x + shift j))).re) ≤
        (if i = j then 1 else 0) + ε := by
    by_cases hij : i = j
    · subst j
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv, hε]
    · simp only [hij, if_false, zero_add]
      have hre (g : G → ℂ) : (𝔼 x, g x).re = 𝔼 x, (g x).re := by
        simp only [Finset.expect, Complex.re_nnqsmul, Complex.re_sum]
      rw [← hre]
      exact (Complex.re_le_norm _).trans (hc i j hij)
  calc
    (𝔼 j : Fin H, 𝔼 x : G, (v (x + shift i) * conj (v (x + shift j))).re)
      ≤ (𝔼 j : Fin H, ((if i = j then (1 : ℝ) else 0) + ε)) :=
        Finset.expect_le_expect (fun j _ => diag j)
    _ = (H : ℝ)⁻¹ + ε := by
      rw [Finset.expect_add_distrib, Fintype.expect_const]
      congr 1
      simp


theorem av_linear_eventually_zero {p : ℤ[X]} (hp : p.natDegree = 1) :
    ∀ᶠ m : ℕ in atTop, av m p = 0 := by
  have hc : p.coeff 1 ≠ 0 := by
    rw [← hp, coeff_natDegree]
    intro H
    have := leadingCoeff_eq_zero.mp H
    subst p
    simp at hp
  filter_upwards [eventually_gt_atTop (p.coeff 1).natAbs] with m hm
  haveI : NeZero m := ⟨by omega⟩
  have hc' : (p.coeff 1 : ZMod m) ≠ 0 := by
    intro he
    have h := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he) hc
    simp at h
    omega
  have hf (x : ZMod m) :
      phase p x = ZMod.stdAddChar ((p.coeff 1 : ZMod m) * x) *
        ZMod.stdAddChar (p.coeff 0 : ZMod m) := by
    unfold phase
    have he := eq_X_add_C_of_natDegree_le_one hp.le
    have hx : p.eval₂ (Int.castRingHom (ZMod m)) x =
        (p.coeff 1 : ZMod m) * x + (p.coeff 0 : ZMod m) := by
      conv_lhs => rw [he]
      simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X]; rfl
    rw [hx, AddChar.map_add_eq_mul]
  rw [av_eq, Fintype.expect_eq_sum_div_card]
  have hz : ∑ i : ZMod m, ZMod.stdAddChar ((p.coeff 1 : ZMod m) * i) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hc')
  simp only [hf, ← Finset.sum_mul, hz, zero_mul, zero_div]

theorem av_tendsto_zero (p : ℤ[X]) (hp : 0 < p.natDegree) :
    Tendsto (fun m : ℕ => av m p) atTop (𝓝 0) := by
  generalize hn : p.natDegree = n at hp
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hn1 : n = 1
    · apply tendsto_const_nhds.congr'
      filter_upwards [av_linear_eventually_zero (hn.trans hn1)] with m hm
      exact hm.symm
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨H, hH⟩ := exists_nat_one_div_lt (show 0 < ε^2/2 by positivity)
    have hH' : ((H+1 : ℕ) : ℝ)⁻¹ < ε^2/2 := by
      push_cast
      simpa [one_div] using hH
    let D := Fin (H+1)
    let shift (i j : D) : ℤ := (i.val : ℤ) - j.val
    have heach (ij : D × D) : ∀ᶠ m : ℕ in atTop, ij.1 ≠ ij.2 →
        ‖av m (diffPoly p (shift ij.1 ij.2))‖ < ε^2/2 := by
      by_cases hij : ij.1 = ij.2
      · simp [hij]
      have hs : shift ij.1 ij.2 ≠ 0 := by
        intro hz
        apply hij
        apply Fin.ext
        dsimp [shift] at hz
        omega
      have hdeg : (diffPoly p (shift ij.1 ij.2)).natDegree = n-1 := by
        rw [diffPoly_degree p (by omega) _ hs, hn]
      have ht := ih (n-1) (by omega) _ hdeg (by omega)
      have := (Metric.tendsto_nhds.mp ht) (ε^2/2) (by positivity)
      simpa [hij, dist_zero_right] using this
    have hall := (Set.toFinite (Set.univ : Set (D × D))).eventually_all.mpr
      (fun ij _ => heach ij)
    filter_upwards [hall, eventually_gt_atTop (0 : ℕ)] with m hm hmpos
    haveI : NeZero m := ⟨by omega⟩
    rw [dist_zero_right]
    have hh := corr_bound (phase p : ZMod m → ℂ) (H+1) (by omega)
      (fun i => (i.val : ZMod m)) (norm_phase p) (ε^2/2) (by positivity) ?_
    · rw [Complex.normSq_eq_norm_sq, ← av_eq] at hh
      nlinarith [norm_nonneg (av m p)]
    · intro i j hij
      have hm' := hm (i,j) (Set.mem_univ _) hij
      rw [av_eq] at hm'
      apply le_of_lt
      convert hm' using 2
      rw [← expect_translate (fun x => phase (diffPoly p (shift i j)) x)
        (j.val : ZMod m)]
      refine Finset.expect_congr rfl (fun x _ => ?_)
      rw [phase_diff]
      dsimp [shift]
      push_cast
      congr 2; ring

#print axioms av_tendsto_zero
end MO518117

/-! ## Torus -/
namespace MO518117
open Polynomial Finset Filter MeasureTheory AddCircle UnitAddTorus
open scoped BigOperators Topology

abbrev Torus := UnitAddTorus (Fin 19)
attribute [local instance] Real.fact_zero_lt_one
noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

noncomputable def trajectory {m : ℕ} [NeZero m] (x : ZMod m) : Torus :=
  fun i => ZMod.toAddCircle ((orbit (i.val+1)).eval₂ (Int.castRingHom (ZMod m)) x)

noncomputable def linOrbit (k : Fin 19 → ℤ) : ℤ[X] :=
  ∑ i, C (k i) * orbit (i.val+1)

theorem linOrbit_degree_pos {k : Fin 19 → ℤ} (hk : k ≠ 0) :
    0 < (linOrbit k).natDegree := by
  classical
  let s := (univ : Finset (Fin 19)).filter (fun i => k i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
    exact ⟨i, by simpa [s] using hi⟩
  let j := s.max' hs
  have hj : k j ≠ 0 := (mem_filter.mp (max'_mem s hs)).2
  let d := (orbit (j.val+1)).natDegree
  have hd : 0 < d := (Nat.zero_le _).trans_lt (orbit_degree_step j.val)
  have he : (linOrbit k).coeff d = (C (k j) * orbit (j.val+1)).coeff d := by
    rw [linOrbit, finset_sum_coeff]
    apply sum_eq_single j
    · intro i _ hij
      by_cases hki : k i = 0
      · simp [hki]
      have hij' : i < j := lt_of_le_of_ne (le_max' s i (by simp [s, hki])) hij
      apply coeff_eq_zero_of_natDegree_lt
      rw [natDegree_C_mul hki]
      exact orbit_degree_mono (by
        have : i.val < j.val := hij'
        omega)
    · simp
  have hjd : (C (k j) * orbit (j.val+1)).natDegree = d := natDegree_C_mul hj
  apply hd.trans_le
  apply le_natDegree_of_ne_zero
  rw [he, ← hjd, coeff_natDegree]
  apply leadingCoeff_ne_zero.mpr
  intro hz
  rw [hz, natDegree_zero] at hjd
  omega

theorem char_trajectory {m : ℕ} [NeZero m] (k : Fin 19 → ℤ) (x : ZMod m) :
    mFourier k (trajectory x) = phase (linOrbit k) x := by
  have sums (s : Finset (Fin 19)) (f : Fin 19 → ZMod m) :
      ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi, ih, AddChar.map_add_eq_mul]
  simp only [mFourier, ContinuousMap.coe_mk, trajectory, fourier_apply, ← map_zsmul,
    phase, linOrbit, eval₂_finset_sum, eval₂_mul, eval₂_C, sums]
  apply Finset.prod_congr rfl
  intro i _
  rw [zsmul_eq_mul]; rfl

noncomputable def sample (m : ℕ) (f : C(Torus, ℂ)) : ℂ :=
  if hm : m = 0 then 0 else
    letI : NeZero m := ⟨hm⟩
    𝔼 x : ZMod m, f (trajectory x)

theorem sample_eq {m : ℕ} [NeZero m] (f : C(Torus, ℂ)) :
    sample m f = 𝔼 x : ZMod m, f (trajectory x) := by simp [sample, NeZero.ne m]

theorem int_char (k : Fin 19 → ℤ) :
    (∫ x : Torus, mFourier k x) = if k = 0 then 1 else 0 := by
  classical
  have h := (orthonormal_iff_ite.mp
    (orthonormal_mFourier (d := Fin 19))) 0 k
  simpa only [ContinuousMap.inner_toLp, ← mFourier_neg, ← mFourier_add,
    neg_zero, add_zero, eq_comm] using h

theorem tendsto_sample_char (k : Fin 19 → ℤ) :
    Tendsto (fun m => sample m (mFourier k)) atTop (𝓝 (∫ x : Torus, mFourier k x)) := by
  classical
  by_cases hk : k = 0
  · subst k
    rw [int_char, if_pos rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm
    haveI : NeZero m := ⟨hm⟩
    rw [sample_eq, mFourier_zero]
    simp
  · rw [int_char, if_neg hk]
    apply (av_tendsto_zero _ (linOrbit_degree_pos hk)).congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm
    haveI : NeZero m := ⟨hm⟩
    simp only [sample_eq, av_eq, char_trajectory]


theorem continuous_integrable_torus {E : Type*} [NormedAddCommGroup E] (f : C(Torus,E)) :
    Integrable f volume :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem sample_add {m : ℕ} [NeZero m] (f g : C(Torus,ℂ)) :
    sample m (f+g) = sample m f + sample m g := by
  simp [sample_eq, Finset.expect_add_distrib]

theorem sample_sub {m : ℕ} [NeZero m] (f g : C(Torus,ℂ)) :
    sample m (f-g) = sample m f - sample m g := by
  simp [sample_eq, Finset.expect_sub_distrib]

theorem sample_smul {m : ℕ} [NeZero m] (a : ℂ) (f : C(Torus,ℂ)) :
    sample m (a • f) = a • sample m f := by
  simp [sample_eq, Finset.mul_expect]

theorem norm_sample_le {m : ℕ} [NeZero m] (f : C(Torus,ℂ)) :
    ‖sample m f‖ ≤ ‖f‖ := by
  rw [sample_eq]
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  exact Finset.expect_le Finset.univ_nonempty (fun x _ => f.norm_coe_le_norm _)

theorem norm_int_le (f : C(Torus,ℂ)) :
    ‖∫ x, f x‖ ≤ ‖f‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure Torus))
    (f := fun x => f x) (C := ‖f‖)
    (Filter.Eventually.of_forall (fun x => f.norm_coe_le_norm x))
  simpa only [measureReal_univ_eq_one, mul_one] using h

theorem tendsto_sample_span (f : C(Torus,ℂ))
    (hf : f ∈ Submodule.span ℂ (Set.range (mFourier (d := Fin 19)))) :
    Tendsto (fun m => sample m f) atTop (𝓝 (∫ x, f x)) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨k,rfl⟩ := h
    exact tendsto_sample_char k
  | zero =>
    have h : ∀ m, sample m (0 : C(Torus,ℂ)) = 0 := by
      intro m
      by_cases hm : m = 0
      · simp [hm,sample]
      haveI : NeZero m := ⟨hm⟩
      simp [sample_eq]
    simpa only [h, ContinuousMap.zero_apply, integral_zero] using
      (tendsto_const_nhds (x := (0 : ℂ)) (f := (atTop : Filter ℕ)))
  | add f g hf hg h1 h2 =>
    rw [show (∫ x, (f+g) x) = (∫ x, f x) + ∫ x, g x by
      exact integral_add (continuous_integrable_torus f) (continuous_integrable_torus g)]
    apply (h1.add h2).congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm
    haveI : NeZero m := ⟨hm⟩
    exact (sample_add f g).symm
  | smul a f hf ih =>
    rw [show (∫ x, (a • f) x) = a • ∫ x, f x by
      exact integral_smul a f]
    apply (ih.const_smul a).congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm
    haveI : NeZero m := ⟨hm⟩
    exact (sample_smul a f).symm

theorem tendsto_sample (f : C(Torus,ℂ)) :
    Tendsto (fun m => sample m f) atTop (𝓝 (∫ x, f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let S := Submodule.span ℂ (Set.range (mFourier (d := Fin 19)))
  have hd : f ∈ closure (S : Set C(Torus,ℂ)) := by
    change f ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hd (ε/3) (by positivity)
  have h1 := (Metric.tendsto_nhds.mp (tendsto_sample_span g hg)) (ε/3) (by positivity)
  filter_upwards [h1, eventually_ne_atTop (0 : ℕ)] with m hm hm0
  haveI : NeZero m := ⟨hm0⟩
  have hb : dist (sample m f) (sample m g) < ε/3 := by
    rw [dist_eq_norm, ← sample_sub]
    exact (norm_sample_le (f-g)).trans_lt (by simpa only [dist_eq_norm] using hfg)
  have hc : dist (∫ x, g x) (∫ x, f x) < ε/3 := by
    rw [dist_comm, dist_eq_norm, ← integral_sub
      (continuous_integrable_torus f) (continuous_integrable_torus g)]
    exact (norm_int_le (f-g)).trans_lt (by simpa only [dist_eq_norm] using hfg)
  have ht := dist_triangle4 (sample m f) (sample m g) (∫ x, g x) (∫ x, f x)
  linarith

#print axioms tendsto_sample

theorem eventually_hits (U : Set Torus) (ho : IsOpen U) (hn : U.Nonempty) :
    ∀ᶠ m : ℕ in atTop, ∀ (_ : NeZero m), ∃ x : ZMod m, trajectory x ∈ U := by
  obtain ⟨z,hz⟩ := hn
  obtain ⟨f,hout,hin,hbd⟩ := exists_continuous_zero_one_of_isClosed ho.isClosed_compl
    (isClosed_singleton (x := z)) (by simpa [Set.disjoint_singleton_right] using hz)
  have fz : f z = 1 := hin (Set.mem_singleton z)
  let g : C(Torus,ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hpos : 0 < ∫ x, f x := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (hbd x).1)
      (continuous_integrable_torus f)).2
    have hU : IsOpen {x : Torus | f x ≠ 0} := isOpen_ne.preimage f.continuous
    exact hU.measure_pos volume ⟨z, by simp [fz]⟩
  have hne : (∫ x, g x) ≠ 0 := by
    change (∫ x, (f x : ℂ)) ≠ 0
    rw [integral_complex_ofReal]
    exact_mod_cast hpos.ne'
  filter_upwards [(tendsto_sample g).eventually_ne hne] with m hm hinst
  letI : NeZero m := hinst
  by_contra! h
  apply hm
  rw [sample_eq]
  have hz' (x : ZMod m) : g (trajectory x) = 0 := by
    change ((f (trajectory x) : ℝ) : ℂ) = 0
    rw [hout (h x)]
    simp
  simp only [hz', Finset.expect_const_zero]

def half (b : Bit) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' (if b = 1 then Set.Ioo (1/2 : ℝ) 1 else Set.Ioo 0 (1/2))

theorem isOpen_half (b : Bit) : IsOpen (half b) := by
  apply QuotientAddGroup.isOpenMap_coe
  split_ifs <;> exact isOpen_Ioo

theorem nonempty_half (b : Bit) : (half b).Nonempty := by
  apply Set.Nonempty.image
  split_ifs
  · exact ⟨3/4, by norm_num⟩
  · exact ⟨1/4, by norm_num⟩

theorem half_detect {m : ℕ} [NeZero m] {b : Bit} {r : ZMod m}
    (hh : ZMod.toAddCircle r ∈ half b) : b = 1 ↔ m ≤ 2*r.val := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hr : (r.val / (m : ℝ)) ∈ Set.Ico (0 : ℝ) (0+1) := by
    constructor
    · positivity
    · have hlt : (r.val : ℝ) < m := by exact_mod_cast ZMod.val_lt r
      simpa using (div_lt_one hm).mpr hlt
  rcases hh with ⟨y,hy,he⟩
  have hy' : y ∈ Set.Ico (0 : ℝ) (0+1) := by
    unfold half at *
    split_ifs at hy <;> constructor <;> linarith [hy.1,hy.2]
  rw [ZMod.toAddCircle_apply] at he
  have hyEq : y = r.val / (m : ℝ) := (AddCircle.coe_eq_coe_iff_of_mem_Ico hy' hr).mp he
  subst y
  by_cases hb : b = 1
  · simp only [hb, if_true] at hy
    have hlt : (m : ℝ) < 2 * r.val := by
      have := (lt_div_iff₀ hm).mp hy.1
      linarith
    have hlt' : m < 2 * r.val := by exact_mod_cast hlt
    exact ⟨fun _ => hlt'.le, fun _ => hb⟩
  · simp only [hb, if_false] at hy
    have hlt : (2 : ℝ) * r.val < m := by
      have := (div_lt_iff₀ hm).mp hy.2
      linarith
    have hlt' : 2 * r.val < m := by exact_mod_cast hlt
    exact ⟨fun h => (hb h).elim, fun h => (hlt'.not_ge h).elim⟩

/-- The original recurrence admits an optimal code for every sufficiently large odd modulus.
    In fact the first seed may always be chosen to be zero. -/
theorem eventually_odd_optimal :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → m % 2 = 1 →
      ∃ b : ℤ, 0 ≤ b ∧ b < (m : ℤ) ∧
        (∀ u : Fin 4 → Bit, (∃ i, u i ≠ 0) → 4 ≤ weight m 0 b u) ∧
        weight m 0 b ![1,0,0,0] = 4 := by
  classical
  let U : Set Torus := Set.univ.pi (fun i : Fin 19 => half (goodMask i.succ))
  have ho : IsOpen U := isOpen_set_pi (Set.toFinite _) (fun i _ => isOpen_half _)
  have hn : U.Nonempty := by
    choose x hx using (fun i : Fin 19 => nonempty_half (goodMask i.succ))
    exact ⟨x, fun i _ => hx i⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_hits U ho hn)
  refine ⟨M,?_⟩
  intro m hm hmod
  have hpos : 0 < m := by omega
  letI : NeZero m := ⟨hpos.ne'⟩
  obtain ⟨x,hx⟩ := hM m hm inferInstance
  let t : ℤ := x.val
  have ht : (t : ZMod m) = x := by simp [t]
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hpos
  have hmodZ : (m : ℤ) % 2 = 1 := by exact_mod_cast hmod
  have hh (i : Fin 20) : goodMask i = 1 ↔ (m : ℤ) ≤ 2 * ((orbit i.val).eval t % m) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [goodMask, orbit, hpos.ne']
    have hj := half_detect (hx j (Set.mem_univ _))
    change goodMask j.succ = 1 ↔ m ≤ 2 *
      ((orbit (j.val+1)).eval₂ (Int.castRingHom (ZMod m)) x).val at hj
    have he : (orbit (j.val+1)).eval₂ (Int.castRingHom (ZMod m)) x =
        (((orbit (j.val+1)).eval t : ℤ) : ZMod m) := by
      rw [← ht]
      exact eval₂_at_apply _ _
    rw [he] at hj
    change goodMask j.succ = 1 ↔ (m : ℤ) ≤ 2 * ((orbit (j.val+1)).eval t % m)
    rw [← ZMod.val_intCast (n := m)]
    exact_mod_cast hj
  have hw := goodMask_weight (mod_half_builds_mask hmZ hmodZ hh)
  refine ⟨2*t % m, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hmZ, ?_, ?_⟩
  · intro u hu
    rw [hw]
    exact goodMask_lower u hu
  · rw [hw]
    exact goodMask_attained

#print axioms eventually_odd_optimal
end
end MO518117

#print axioms MO518117.eventually_odd_optimal
#print axioms MO518117.even_has_weight_two
#print axioms MO518117.seventeen_fails
