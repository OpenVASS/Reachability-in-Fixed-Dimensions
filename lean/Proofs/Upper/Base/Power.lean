import Statements.Base
import Proofs.Upper.Line.Theorem

namespace VASS.Ordinary.Raw.Line

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c a h : List (Arc d)} {cs : List (List (Arc d))}

open Linear Travel

def form (x y : Config d) (u c v : List (Arc d)) (b : ℕ) : Sheet d :=
  ⟨1,fun i _ => effect c i,effect (u ++ c ++ v),clip b x,clip b y,∅,∅⟩

def dataSize (b : ℕ) := 1 + 2*b + 2*b*b

theorem form_size (hs : shape G x.pc y.pc b u c v) (hv : BoundUpdates G b)
    (hb : dataSize b ≤ B) : (form x y u c v b).Size B := by
  obtain ⟨hl,p,hu,hc,hv'⟩ := hs
  unfold dataSize at hb
  rw [mul_assoc 2 b b] at hb
  refine ⟨show 1 ≤ B by omega,?_,?_,fun _ => (min_le_right ..).trans ?_,
    fun _ => (min_le_right ..).trans ?_⟩
  · intro i _
    exact (effect_bound hc.subset i b (fun _ h => hv _ h _)).trans
      ((Nat.mul_le_mul_right b (show c.length ≤ b by omega)).trans (by omega))
  · intro i
    have hw := (hu.append hc).append hv'
    exact (effect_bound hw.subset i b (fun _ h => hv _ h _)).trans
      ((Nat.mul_le_mul_right b (show (u ++ c ++ v).length ≤ b by simpa only [List.length_append] using hl)).trans (by omega))
  · rw [mul_assoc];omega
  · rw [mul_assoc];omega

theorem balance (x y : Config d) (u c v : List (Arc d)) (b : ℕ)
    (k : Fin 1 → ℕ) (i : Fin d) :
    Linear.read ((form x y u c v b).column i) k + (form x y u c v b).offset i =
      effect (u ++ copies c (k 0 + 1) ++ v) i := by
  simp only [form,Linear.read,Fin.sum_univ_one,effect_append,effect_copies,Nat.cast_add,Nat.cast_one]
  ring

theorem holds (hw : Run G x (u ++ copies c (n+1) ++ v) y) (b : ℕ) :
    (form x y u c v b).Equations x.stock y.stock (fun _ => n) := by
  refine fun i => ⟨min_le_left ..,min_le_left ..,?_⟩
  rw [add_assoc,balance]
  exact hw.effect_eq _

theorem first_guard (hw : Run G x (u ++ copies c (n+1) ++ v) y) :
    Legal Finset.univ (stocks x) (u ++ c) := by
  have h := actual (S := Finset.univ) (x := stocks x) hw (fun _ _ => rfl)
  rw [copies_succ,← List.append_assoc u] at h
  exact (legal_cut (legal_cut h).1).1

theorem last_guard (hw : Run G x (u ++ copies c (n+1) ++ v) y) :
    Legal Finset.univ (stocks y) (back v ++ back c) := by
  have h := hw.reverse
  rw [back_append,back_append,back_copies,← List.append_assoc] at h
  exact first_guard h

theorem extra (hs : shape G p q b u c v) (hb : dataSize b ≤ B)
    (ht : 0 < M) (hn : n ≤ M) :
    (u ++ copies c (n+1) ++ v).length ≤ B*M := by
  have h₁ := hs.1
  have h₂ := Nat.mul_le_mul hn (show c.length ≤ b by omega)
  have h₃ := Nat.le_mul_of_pos_left b ht
  unfold dataSize at hb
  have h₄ := Nat.mul_le_mul_right M (show 2*b ≤ B by omega)
  rw [mul_assoc,mul_comm b M,two_mul] at h₄
  rw [List.length_append,List.length_append,copies_length,Nat.succ_mul]
  omega

end VASS.Ordinary.Raw.Line
