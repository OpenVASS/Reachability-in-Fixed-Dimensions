import Statements.TapeCode
import Proofs.Upper.TapeFit.Theorem

namespace VASS.Ordinary.Raw.Reward.Layers.Tape

open Journey Finset
variable {d p q n b t r L H M N K T W : ℕ} {G E w u : List (Arc d)}
    {x y : Config d} {π : Price d} {i j k l : Fin d} {σ : ℤ} {C : Chart d}
    {A : Tape d} {F : Frame} {m : ℕ → ℕ} {v : Key → ℕ}
    {X Y : Stocking d} {P : Packet}

def constant (a : ℕ) : Affine := ⟨a,0⟩

def adjust (P : Key → ℕ) (c p : ℕ) : Affine :=
  ⟨c,fun z => ((p*P z : ℕ) : ℤ)⟩

def travel (A : Tape d) (F : Frame) (l : Fin d) : Affine :=
  ⟨A.anchor F A.length l,fun z => A.flow (F.column z).2.2 A.length l⟩

def cushion (n L p q : ℕ) : Affine :=
  ⟨keep n L p q,fun _ => rate L⟩

def startForm (F : Frame) (p : ℕ) := adjust (fun z => (F.column z).1) F.x p
def otherForm (F : Frame) (q : ℕ) := adjust (fun z => (F.column z).2.1) F.y q

@[simp] theorem constant_val (a : ℕ) (v : Key → ℕ) :
    (constant a).val v = a := by simp [constant,Affine.val,Linear.read]

theorem adjust_val (P : Key → ℕ) (c p : ℕ) (v : Key → ℕ) :
    (adjust P c p).val v = ((c + p * ∑ z, v z * P z : ℕ) : ℤ) := by
  simp only [Affine.val,adjust,Linear.read,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem travel_val (A : Tape d) (F : Frame) (X : Stocking d) (v : Key → ℕ) (l : Fin d) :
    X l + (A.travel F l).val v = A.read X (F.counts v) A.length l := by
  rw [compose,flow_packet]
  simp only [Affine.val,travel,Linear.read,← add_assoc]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem cushion_val (n L p q : ℕ) (v : Key → ℕ) :
    (cushion n L p q).val v = ((keep n L p q + rate L * ∑ z, v z : ℕ) : ℤ) := by
  simp only [Affine.val,cushion,Linear.read,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,mul_sum]

theorem start_val (F : Frame) (p : ℕ) (v : Key → ℕ) :
    (startForm F p).val v = F.start p v := by
  rw [startForm,adjust_val,Frame.start,Frame.packet,Prod.fst_sum]
  have he (z : Key) : (v z • F.column z).1 = v z * (F.column z).1 := by
    change v z • (F.column z).1 = _
    rw [smul_eq_mul]
  simp only [he]

theorem other_val (F : Frame) (q : ℕ) (v : Key → ℕ) :
    (otherForm F q).val v = F.other q v := by
  rw [otherForm,adjust_val,Frame.other,Frame.packet,Prod.snd_sum,Prod.fst_sum]
  have he (z : Key) : (v z • F.column z).2.1 = v z * (F.column z).2.1 := by
    change v z • (F.column z).2.1 = _
    rw [smul_eq_mul]
  simp only [he]

end VASS.Ordinary.Raw.Reward.Layers.Tape
