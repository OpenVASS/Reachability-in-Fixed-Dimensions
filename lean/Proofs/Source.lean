import Proofs.Packing

/-!
A fixed total decider gives the asymmetric source property needed in §2.
There is no accepting run of any length on a negative input. On a positive
input two tests per decider step suffice. The very large scratch capacity
is chosen only after that computation has been fixed.
-/

namespace VASS.Machine

noncomputable section

open Function Control

variable {m q : ℕ} (M : Machine m q)

def Trace (i j : Fin q) (a b : Pair) (_ : ℕ) : Prop :=
  ∀ x : Config m q, x.1 = i → a = repr x →
    ∃ t, (M.next^[t] x).1 = j ∧ b = repr (M.next^[t] x)

theorem trace_join (j : Fin q) : Joins M.Trace j := by
  intro i k a b c s t g h x hx ha
  obtain ⟨u,hu,hu'⟩ := g x hx ha
  obtain ⟨v,hv,hv'⟩ := h _ hu hu'
  exact ⟨v+u,by rw [iterate_add_apply]; exact hv,by rw [iterate_add_apply]; exact hv'⟩

def paths := close M.edge (List.finRange q)

theorem paths_sound {i j : Fin q} {a b : Pair} {s : ℕ} (h : M.paths i j a b s) :
    M.Trace i j a b s := by
  refine close_sound (R := M.edge) ?_ ?_ M.trace_join h
  · intro i j a b n he x hx ha
    subst i; subst a
    obtain ⟨u,v,_⟩ := (M.edge_iff x j b n).mp he
    exact ⟨1,u,v⟩
  · intro i a x hx ha
    exact ⟨0,hx,ha⟩

theorem paths_full (x : Config m q) (t : ℕ) :
    M.paths x.1 (M.next^[t] x).1 (repr x) (repr (M.next^[t] x)) (2*t) := by
  induction t with
  | zero => exact close_refl _ _ _
  | succ t ih =>
    rw [iterate_succ_apply',Nat.mul_succ]
    exact close_join (List.mem_finRange _) ih
      (close_edge _ ((M.edge_iff _ _ _ _).mpr ⟨rfl,rfl,rfl⟩))

variable {X : Type} {V : (X → ℕ) → Prop} {r : ℕ}

def toAccept (a b : Pair) (n : ℕ) :=
  ∃ j, M.code j = .halt true ∧ M.paths M.start j a b n

theorem sim_accept (hr : 0 < r) : Sim V r (fun _ => M.toAccept) := by
  classical
  have H (l : List (Fin q)) :
      Sim V r (fun _ a b n => ∃ j ∈ l, M.code j = .halt true ∧ M.paths M.start j a b n) := by
    induction l with
    | nil => simpa [Cost.fail] using (Sim.fail (V := V) (r := r))
    | cons j l ih =>
      by_cases hj : M.code j = .halt true
      · apply ((sim_close (sim_edge hr M) (List.finRange _) M.start j).alt ih).congr
        simp [Cost.alt,hj,paths]
      · apply ih.congr
        simp [hj]
  simpa [toAccept] using H (List.finRange q)

def source (w : Word) : Cost :=
  (Cost.pure (pushL (prime M.input ^ inputCode w))).seq M.toAccept

theorem input_code (k : ℕ) : Arithmetic (inputs k) inputCode := by
  have he : ∀ (n : ℕ) (w : Word), encode (List.replicate n false ++ w) = 2^n*encode w := by
    intro n w
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append,encode,ih,pow_succ']
      simp [Nat.mul_assoc]
  have h : inputCode = fun w => 2^w.length*(2*encode w+1) := by
    funext w
    rw [inputCode,inputBits,he,encode];rfl
  rw [h]
  exact ((Arithmetic.const 2).pow (.var (.inr (.inl rfl)))).mul
    (((Arithmetic.const 2).mul (.var (.inl rfl))).add (.const 1))

theorem sim_source {k : ℕ} (hr : 0 < r) : Sim (inputs k) r M.source :=
  (sim_pushL ((Arithmetic.const _).pow (input_code k))).seq (M.sim_accept hr)

theorem source_iff (w : Word) (b : Pair) (n : ℕ) :
    M.source w (0,0) b n ↔ M.toAccept (repr (M.initial w)) b n := by
  unfold source repr
  rw [number_init]
  constructor
  · rintro ⟨⟨u,v⟩,i,j,⟨⟨h,h'⟩,rfl⟩,e,rfl⟩
    change u = 0 + _ at h
    change 0 = v at h'
    rw [Nat.zero_add] at h
    subst u; subst v
    rwa [Nat.zero_add]
  · intro h
    exact ⟨(prime M.input ^ inputCode w,0),0,n,⟨⟨(Nat.zero_add _).symm,rfl⟩,rfl⟩,h,(Nat.zero_add _).symm⟩

theorem answer_unique {w : Word} {s t : ℕ} {a b : Bool}
    (h : M.answers w s a) (g : M.answers w t b) : a = b := by
  have after {u : ℕ} {r : Bool} (hr : M.answers w u r) (v : ℕ) :
      M.answers w (v+u) r := by
    have e : M.next (M.next^[u] (M.initial w)) = M.next^[u] (M.initial w) := by
      unfold answers at hr
      rw [next,hr]
    unfold answers
    rw [iterate_add_apply,iterate_fixed e]
    exact hr
  have ha := after h t
  have hb := after g s
  rw [Nat.add_comm] at ha
  exact Instruction.halt.inj (Eq.trans (Eq.symm ha) hb)

theorem source_sound {w : Word} {b : Pair} {n t : ℕ} {a : Bool}
    (h : M.source w (0,0) b n) (ha : M.answers w t a) : a = true := by
  obtain ⟨j,hj,hp⟩ := (M.source_iff _ _ _).mp h
  obtain ⟨u,hu,_⟩ := M.paths_sound hp (M.initial w) rfl rfl
  exact M.answer_unique ha (show M.answers w u true from by unfold answers; rwa [hu])

theorem source_full {w : Word} {t : ℕ} (h : M.answers w t true) :
    ∃ b, M.source w (0,0) b (2*t) := by
  exact ⟨_,(M.source_iff _ _ _).mpr ⟨_,h,M.paths_full (M.initial w) t⟩⟩

end
end VASS.Machine
