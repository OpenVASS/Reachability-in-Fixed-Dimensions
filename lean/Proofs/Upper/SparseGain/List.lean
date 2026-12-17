import Proofs.Upper.SparseGain.Marker

namespace VASS.Linear

namespace Selection

variable {α : Type} {m : ℕ} {a : α} {f : Fin m → α} {x : Fin m → ℕ}

def expand (f : Fin m → α) (x : Fin m → ℕ) : List α :=
  (List.ofFn fun j => List.replicate (x j) (f j)).flatten

theorem length (f : Fin m → α) (x : Fin m → ℕ) : (expand f x).length = ∑ j, x j := by
  simp [expand,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem member (h : a ∈ expand f x) : ∃ j ∈ support x, f j = a := by
  obtain ⟨l,hl,ha⟩ := List.mem_flatten.mp h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨hp,he⟩ := List.mem_replicate.mp ha
  exact ⟨j,(mem_support _).mpr (Nat.pos_of_ne_zero hp),he.symm⟩

theorem card [DecidableEq α] (f : Fin m → α) (x : Fin m → ℕ) :
    (expand f x).toFinset.card ≤ (support x).card := by
  apply le_trans _ (Finset.card_image_le (s := support x) (f := f))
  exact Finset.card_le_card fun _ h => Finset.mem_image.mpr (member (List.mem_toFinset.mp h))

theorem sum (f : Fin m → α) (x : Fin m → ℕ) (g : α → ℤ) :
    ((expand f x).map g).sum = read (fun j => g (f j)) x := by
  rw [expand,List.map_flatten,List.sum_flatten,List.map_ofFn,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_comm]

theorem ones (l : List α) (g : α → ℤ) :
    read (fun j => g (l.get j)) (fun _ => 1) = (l.map g).sum := by
  simp only [read,Nat.cast_one,mul_one]
  have he := congrArg List.sum (List.map_ofFn l.get g)
  rw [List.ofFn_get,List.sum_ofFn] at he
  exact he.symm

end Selection

theorem sparse_list : SparseList := by
  intro α _ d f U l M h hf
  let A : Fin l.length → U → ℤ := fun j i => f (l.get j) i
  have ha : Fits M A := fun j i => hf _ (l.get_mem j) _ i.property
  have hg : Gains A (fun _ => 1) := by
    intro i
    exact (h _ i.property).trans_eq (Selection.ones l (fun a => f a i)).symm
  obtain ⟨x,hx,hs,hl⟩ := sparse_gain ha hg
  rw [Fintype.card_coe] at hs hl
  refine ⟨Selection.expand l.get x,?_,?_,(Selection.card ..).trans hs,by rw [Selection.length];exact hl⟩
  · intro a ha
    obtain ⟨j,_,rfl⟩ := Selection.member ha
    exact l.get_mem _
  · intro i hi
    rw [Selection.sum]
    exact hx ⟨i,hi⟩

end VASS.Linear
