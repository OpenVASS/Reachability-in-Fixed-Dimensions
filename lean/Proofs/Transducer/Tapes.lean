import Proofs.Transducer.Simulation
import Proofs.Complexity.Bounds

/-!
Each work tape contains a single marker. Its head position measures a
counter. The first transition writes all the markers. The transition
table is finite because both the control locations and the registers
referred to in a fixed program are bounded.
-/

namespace VASS.Printer

open Function

def tape (n : ℕ) : WorkTape := ⟨n,fun i => decide (i = 0)⟩

def safe (b : Bool) : Move → Move
  | .left => if b then .stay else .left
  | m => m

theorem tape_step (n : ℕ) (m : Move) :
    (tape n).tick (decide (n = 0),safe (decide (n = 0)) m) = tape (adjust n m) := by
  have hu : update (fun i : ℤ => decide (i = 0)) (n : ℤ) (decide (n = 0)) =
      (fun i : ℤ => decide (i = 0)) := by
    simp
  simp only [WorkTape.tick,tape,hu]
  congr 1
  cases m <;> cases n <;> simp [safe,adjust,Move.shift]

theorem tape_init : (WorkTape.mk 0 (fun _ => false)).tick (true,.stay) = tape 0 := by
  simp only [tape,WorkTape.tick,Move.shift,Int.add_zero]
  congr 1
  funext i
  by_cases h : i = 0
  · subst i;simp
  · simp [h,update_of_ne]

def Ins.count : Ins → ℕ
  | .inc i _ | .dec i _ | .branch i _ _ _ => i+1
  | _ => 0

theorem register_bound (f : Table) (m : ℕ) : ∃ r, ∀ i < m, (f i).count ≤ r := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨r,h⟩ := ih
    refine ⟨max r (f n).count,fun i hi => ?_⟩
    by_cases e : i = n
    · subst i;exact le_max_right ..
    · exact (h i (by omega)).trans (le_max_left ..)

variable {f : Table} {m r : ℕ}

def extend (s : Fin r → Bool) (i : ℕ) := if h : i < r then s ⟨i,h⟩ else false

theorem Ins.restrict (a : Ins) (ha : a.count ≤ r) (x : Reg) (u : Option Bool) :
    a.act u (extend (fun i : Fin r => flags x i.val)) = a.act u (flags x) := by
  cases a with
  | branch i j k b =>
    simp only [count] at ha
    simp only [act,extend,dif_pos (show i < r by omega)]
  | _ => rfl

def label (m n : ℕ) : Fin (m+2) := ⟨min n m+1,by omega⟩

def realize (m : ℕ) (s : Fin r → Bool) (a : Task) : TapeAction (m+2) r :=
  ⟨label m a.dest,a.consume,a.emit,fun i => (s i,safe (s i) (a.motion i.val))⟩

def machine (f : Table) (m r : ℕ) : Transducer (m+2) r where
  start := 0
  code p u s :=
    if p.val = 0 then
      some ⟨label m 0,false,none,fun _ => (true,.stay)⟩
    else
      ((f (p.val-1)).act u (extend s)).map (realize m s)

def inst (m r j : ℕ) (x : Reg) (u w : Word) : Transducer.Config (m+2) r :=
  ⟨label m j,u,w,fun i => tape (x i.val)⟩

structure Fits (f : Table) (m r : ℕ) : Prop where
  terminal : ∀ i ≥ m, f i = .halt
  bounded : ∀ i < m, (f i).count ≤ r

theorem Fits.action (h : Fits f m r) (j : ℕ) (x : Reg) (u w : Word) :
    (machine f m r).action (inst m r j x u w) =
    ((f j).act u.head? (flags x)).map (realize m (fun i : Fin r => flags x i.val)) := by
  have he : f (min j m) = f j := by
    rcases le_total j m with hj | hj
    · rw [min_eq_left hj]
    · rw [min_eq_right hj,h.terminal _ le_rfl,h.terminal _ hj]
  have hr : (f j).count ≤ r := by
    by_cases hj : j < m
    · exact h.bounded j hj
    · rw [h.terminal _ (by omega)];exact Nat.zero_le _
  have ht : (fun i : Fin r => (tape (x i.val)).cell (tape (x i.val)).head) =
      (fun i => flags x i.val) := by funext i; simp [tape,flags]
  simp only [Transducer.action,machine,inst,ht,label,Nat.succ_ne_zero,if_false,
    Nat.add_sub_cancel,he,Ins.restrict _ hr]

theorem initial (f : Table) (m r : ℕ) (u : Word) :
    (machine f m r).next ((machine f m r).initial u) = inst m r 0 (fun _ => 0) u [] := by
  simp [Transducer.next,Transducer.action,Transducer.initial,machine,inst,tape_init]

theorem Fits.one (h : Fits f m r) {j x u a}
    (hg : (f j).act (List.head? u) (flags x) = some a) (w : Word) :
    (machine f m r).next (inst m r j x u w) =
    inst m r a.dest (fun i => adjust (x i) (a.motion i))
      (if a.consume then u.tail else u) (w ++ a.emit.toList) := by
  rw [Transducer.next,h.action,hg]
  simp only [Option.map_some,realize,inst,flags,tape_step]

end VASS.Printer
