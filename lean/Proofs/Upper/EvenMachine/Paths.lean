import Statements.EvenPaths
import Proofs.Upper.EvenMachine.Candidates

namespace VASS.Ordinary.EvenMachine

variable {d m b z y t s : ℕ} {A : Instance d} {x : Config d}
    {a : Arc d} {w : Word} {p : List (Arc d)}
variable {l N : ℕ} {r r' : ℕ → Config d} {G : List (Arc d)} {x' : Config d}

theorem follows_of_run (h : Run G x p x') :
    ∃ r, r 0 = x ∧ r p.length = x' ∧ follows G r p.length := by
  induction h with
  | nil => exact ⟨fun _ => _,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | @cons x y z a p ha hf _ ih =>
    obtain ⟨r,h₀,h₁,hr⟩ := ih
    let q : ℕ → Config d
      | 0 => x
      | k+1 => r k
    refine ⟨q,rfl,h₁,?_⟩
    intro i hi
    cases i with
    | zero => exact ⟨a,ha,by change a.Fires x (r 0); rwa [h₀]⟩
    | succ i => exact hr i (Nat.lt_of_succ_lt_succ hi)

theorem run_of_follows (h : follows G r l) :
    ∃ p, Run G (r 0) p (r l) ∧ p.length = l := by
  induction l with
  | zero => exact ⟨[],.nil _,rfl⟩
  | succ l ih =>
    obtain ⟨p,hp,he⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨a,ha,hf⟩ := h l (by omega)
    exact ⟨p++[a],hp.append (.single ha hf),by simp [he]⟩

theorem certifies.congr (h : certifies A r l) (he : ∀ i ≤ l, r' i = r i) :
    certifies A r' l := by
  refine ⟨(he _ (Nat.zero_le _)).trans h.1,(he _ le_rfl).trans h.2.1,?_⟩
  intro i hi
  rw [he i hi.le,he _ hi]
  exact h.2.2 i hi

theorem certifies.short (h : certifies A r l) (hl : l ≤ N) : Short A N := by
  obtain ⟨p,hp,he⟩ := run_of_follows h.2.2
  rw [h.1,h.2.1] at hp
  exact ⟨p,hp,he.trans_le hl⟩

theorem control_bound (h : certifies (candidate d m b z y) r l) (hb : 0 < b)
    (ht : t ≤ l) : (r t).pc < b := by
  cases t with
  | zero =>
    rw [h.1]
    exact table_lt hb _ _ _ _
  | succ t =>
    obtain ⟨a,ha,hf⟩ := h.2.2 t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    rw [hf.2.1]
    exact table_lt hb _ _ _ _

theorem stock_bound (h : certifies (candidate d m b z y) r l) (hb : 0 < b)
    (ht : t ≤ l) (j : Fin d) : (r t).stock j < (t+1)*b := by
  induction t with
  | zero =>
    rw [h.1,Nat.zero_add,one_mul]
    exact table_lt hb _ _ _ _
  | succ t ih =>
    obtain ⟨a,ha,hf⟩ := h.2.2 t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    have hg := ih (by omega)
    have he := hf.2.2 j
    simp only [arcAt] at he
    have h₁ := table_lt hb (d+1) z (i.val+1) (j.val+1)
    rw [Nat.succ_mul (t+1)]
    omega

end VASS.Ordinary.EvenMachine
