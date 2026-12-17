import Proofs.Generator.Burn

/-! Any schedule on stored digits is safe. For completeness use the
least positive digit. This realizes the iterates defining H. -/

namespace VASS.Gen

open Action

theorem trim_code {n j : ℕ} (hj : j < n) : CCode n (beneath j cut) := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hj
  rw [show n = j+(m+1) by omega]
  exact (cut_code m).beneath j

theorem trim_sound {n j t : ℕ} {x y : Core} (h : beneath j cut t x y) (hx : Form n t x) :
    Before n t j y := by
  obtain ⟨a,⟨u,l,b⟩,⟨v,d,c⟩,hl,rfl,rfl,i,k,w,he,hf,hb,hk,hu⟩ := h
  change l = i::w at he
  change d = k::w at hf
  change b = c at hb
  change i = k+1 at hk
  change u = v at hu
  subst l d b i u
  obtain ⟨hn,ha⟩ := hx
  simp only [prepend,List.append_assoc,List.cons_append,List.length_append,List.length_cons] at hn ha
  refine ⟨?_,?_⟩
  · simpa only [prepend,List.length_append,List.length_cons] using hn
  · simp only [prepend,List.append_assoc,List.cons_append]
    rw [← hl,boost_append,boost];exact ha

theorem trim_full {t z : ℕ} {d : Digits} {a : Bank} (j q : ℕ) :
    Path (beneath j cut t) (stack (j+1) (q+1) d z a) (stack (j+1) q d z a) := by
  apply Multiples.all
  intro k _
  exact ⟨blank j,((0,z,0),(q+1)::d,Dilation k a),((0,z,0),q::d,Dilation k a),
    blank_length j,rfl,rfl,q+1,q,d,rfl,rfl,rfl,rfl,rfl⟩

def unitStep (κ n t : ℕ) : Action Core := fun x y =>
  localize Exp.op t x y ∨
    ∃ j < n, (beneath j cut t ;;ₐ burn κ n j t) x y

def inner (κ n t : ℕ) := (unitStep κ n t).star

theorem unit_code (κ n : ℕ) : CCode n (unitStep κ n) := by
  suffices h : ∀ m ≤ n, CCode n (fun t x y => localize Exp.op t x y ∨
      ∃ j < m, (beneath j cut t ;;ₐ burn κ n j t) x y) from h _ le_rfl
  intro m hm
  induction m with
  | zero =>
    simp only [Nat.not_lt_zero,false_and,exists_false,or_false]
    exact Exp.op_code _
  | succ m ih =>
    have h' := (trim_code hm).seq (burn_code κ (Nat.le_of_succ_le hm))
    intro X V top ht
    apply (((ih (Nat.le_of_succ_le hm)).alt h') ht).mono
    intro D _ hw
    apply hw.congr
    intro i x y
    constructor
    · rintro ((h | ⟨j,hj,h⟩) | h)
      · exact .inl h
      · exact .inr ⟨j,by omega,h⟩
      · exact .inr ⟨m,Nat.lt_succ_self _,h⟩
    · rintro (h | ⟨j,hj,h⟩)
      · exact .inl (.inl h)
      · by_cases he : j = m
        · subst j;exact .inr h
        · exact .inl (.inr ⟨j,by omega,h⟩)

theorem inner_code (κ n : ℕ) : CCode n (inner κ n) := (unit_code ..).star

theorem inner_sound {κ n t : ℕ} (hk : 8*(n+3) ≤ κ)
    {x y : Core} (e : inner κ n t x y) (hx : Form n t x) : Form n t y := by
  apply invariant _ e hx
  rintro x y (⟨he,h⟩ | ⟨j,hj,z,h,g⟩) ha
  · obtain ⟨hn,ha⟩ := ha
    refine ⟨he ▸ hn,?_⟩
    rw [← he]
    exact Exp.op_sound (by simp) h ha
  · exact burn_sound hk hj.le g (trim_sound h ha)

theorem exp_full {κ n t z q : ℕ} {d : Digits} {a : Bank}
    (h : Exact t (stack 0 (q+1) d z a)) :
    ∃ b : Bank, Path (unitStep κ n t) (stack 0 (q+1) d z a) (stack 0 q d (G z) b) ∧
      Exact t (stack 0 q d (G z) b) := by
  obtain ⟨b,e,hb,_⟩ := Exp.op_full (l := d++[t]) (h := q) (z := z) (a := a) (by simp) h
  exact ⟨_,(Path.localize (P := Exp.op) e).mono (fun _ _ h => .inl h),hb⟩

theorem stored_full {κ n t z q j : ℕ} {d : Digits} {a : Bank}
    (hk : 8*(n+3) ≤ κ) (hlen : j+1+d.length = n)
    (h : Exact t (stack (j+1) (q+1) d z a)) :
    ∃ b : Bank, Path (unitStep κ n t) (stack (j+1) (q+1) d z a)
      (stack j (z+offset κ j) (q::d) 0 b) ∧ Exact t (stack j (z+offset κ j) (q::d) 0 b) := by
  have hj : j < n := by omega
  have hd : j+(q::d).length = n := by rw [List.length_cons];omega
  have ha : Tight (blank j ++ boost 0 ((q::d) ++ [t])) 0 z a := by
    simpa only [Exact,stack,List.append_assoc,List.cons_append,argument,boost] using h
  obtain ⟨b,g,hb⟩ := burn_full hk hj.le hd ha
  exact ⟨_,((trim_full j q).seq g).mono (fun _ _ e => .inr ⟨j,hj,e⟩),hb⟩

theorem inner_full {κ n t : ℕ} (hk : 8*(n+3) ≤ κ) (j : ℕ) (d : Digits)
    (hd : j+d.length = n) (q z : ℕ) {a : Bank} (h : Exact t (stack j q d z a)) :
    ∃ b : Bank, Path (inner κ n t) (stack j q d z a) (stack j 0 d ((H κ j)^[q] z) b) ∧
      Exact t (stack j 0 d ((H κ j)^[q] z) b) := by
  induction j generalizing d q z a with
  | zero =>
    induction q generalizing z a with
    | zero => exact ⟨_,Path.refl _ _,h⟩
    | succ q ih =>
      obtain ⟨b,e,hb⟩ := exp_full (κ := κ) (n := n) h
      obtain ⟨c,g,hc⟩ := ih (G z) hb
      rw [Function.iterate_succ_apply]
      exact ⟨_,e.one.trans g,hc⟩
  | succ j ih =>
    induction q generalizing z a with
    | zero => exact ⟨_,Path.refl _ _,h⟩
    | succ q iq =>
      obtain ⟨b,e,hb⟩ := stored_full hk hd h
      have hd' : j+(q::d).length = n := by rw [List.length_cons];omega
      obtain ⟨c,g,hc⟩ := ih (q::d) hd' _ _ hb
      have he : stack j 0 (q::d) ((H κ j)^[z+offset κ j] 0) c =
          stack (j+1) q d (H κ (j+1) z) c := by rw [stack_zero];rfl
      rw [he] at g hc
      obtain ⟨b',g',hb'⟩ := iq _ hc
      rw [Function.iterate_succ_apply]
      exact ⟨_,(e.one.trans g).trans g',hb'⟩

end VASS.Gen
