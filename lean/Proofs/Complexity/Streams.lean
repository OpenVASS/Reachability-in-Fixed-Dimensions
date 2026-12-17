import Proofs.Complexity.Work

/-! The length and binary value of a bounded concatenation are
expressible with bounded sums. No running graph is passed to the body. -/

namespace VASS.Numerical

open Function

variable {X Y α : Type} {k d : ℕ} {V : (X → ℕ) → Prop} {W : (Y → ℕ) → Prop}

def concat (f : ℕ → List α) : ℕ → List α
  | 0 => []
  | n+1 => concat f n ++ f n

theorem concat_succ (f : ℕ → List α) (n : ℕ) :
    concat f (n+1) = f 0 ++ concat (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [concat]
  | succ n ih => rw [concat,ih,concat,List.append_assoc]

def payload : Word → ℕ
  | [] => 0
  | b::w => 2*payload w + b.toNat

theorem payload_append (u v : Word) :
    payload (u++v) = payload u + 2^u.length*payload v := by
  induction u with
  | nil => simp [payload]
  | cons b u ih => rw [List.cons_append,payload,ih,payload,List.length_cons,pow_succ];ring

theorem encode_payload (u : Word) : encode u = payload u + 2^u.length := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [encode,ih,payload,List.length_cons,pow_succ];ring

theorem concat_length (f : ℕ → Word) (n : ℕ) :
    (concat f n).length = sum (fun i => (f i).length) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [concat,List.length_append,ih,sum]

theorem concat_payload (f : ℕ → Word) (n : ℕ) :
    payload (concat f n) =
      sum (fun i => 2^(sum (fun j => (f j).length) i) * payload (f i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [concat,payload_append,ih,concat_length,sum]

def Written (k : ℕ) (V : (X → ℕ) → Prop) (f : X → Word) :=
  Computes k V (fun x => (f x).length) ∧ Computes k V (fun x => payload (f x))

namespace Written

variable {u v : X → Word}

theorem const (a : Word) : Written k V (fun _ => a) := ⟨.const _,.const _⟩

theorem append (h : Written k V u) (g : Written k V v) :
    Written k V (fun x => u x ++ v x) := by
  simp only [Written,List.length_append,payload_append]
  exact ⟨h.1.add g.1,h.2.add (((Computes.const 2).pow h.1).mul g.2)⟩

theorem unary {n : X → ℕ} (h : Computes k V n) :
    Written k V (fun x => List.replicate (n x) false ++ [true]) := by
  apply append _ (const _)
  have he : ∀ i, payload (List.replicate i false) = 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => simp [List.replicate_succ,payload,ih]
  simp only [Written,List.length_replicate,he]
  exact ⟨h,.const _⟩

theorem over {n : X → ℕ} {p : X × ℕ → Word}
    (hn : Computes k V n) (hp : Written k (index V) p) :
    Written k V (fun x => concat (fun i => p (x,i)) (n x)) := by
  let f (z : X × ℕ) := (p z).length
  have he : Computes k (index (index V)) (fun z : (X × ℕ) × ℕ => f (z.1.1,z.2)) := by
    apply hp.1.subst (u := fun z : (X × ℕ) × ℕ => (z.1.1,z.2))
    rintro g (rfl | ⟨a,ha,rfl⟩)
    · exact .idx
    · exact (Computes.var ha).fst.fst
  have hs : Computes k (index V) (fun z => sum (fun j => f (z.1,j)) z.2) :=
    Computes.idx.total he
  simp only [Written,concat_length,concat_payload]
  exact ⟨hn.total hp.1,hn.total (((Computes.const 2).pow hs).mul hp.2)⟩

theorem encode (h : Written k V u) : Computes k V (fun x => VASS.encode (u x)) := by
  simp only [encode_payload]
  exact h.2.add ((Computes.const _).pow h.1)

end Written

def text (g : Graph (Fin d)) : Word :=
  (fields g).flatMap fun n => List.replicate n false ++ [true]

theorem text_append (g h : Graph (Fin d)) : text (g++h) = text g ++ text h := by
  simp [text,fields]

theorem text_concat (g : ℕ → Graph (Fin d)) (n : ℕ) :
    text (concat g n) = concat (fun i => text (g i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [concat,text_append,ih,concat]

/-- A fixed-depth traversal emitting edge triples. -/
inductive Render (k d : ℕ) :
    {X : Type} → ((X → ℕ) → Prop) → (X → Graph (Fin d)) → Prop
  | nil {X : Type} {V : (X → ℕ) → Prop} : Render k d V (fun _ => [])
  | edge {X : Type} {V : (X → ℕ) → Prop} {a b : X → State} (op : UnitOp (Fin d)) :
      Computes k V (fun x => (a x).number) → Computes k V (fun x => (b x).number) →
      Render k d V (fun x => [⟨a x,op,b x⟩])
  | append {X : Type} {V : (X → ℕ) → Prop} {a b : X → Graph (Fin d)} :
      Render k d V a → Render k d V b → Render k d V (fun x => a x ++ b x)
  | over {X : Type} {V : (X → ℕ) → Prop} {n : X → ℕ} {p : X × ℕ → Graph (Fin d)} :
      Computes k V n → Render k d (index V) p →
      Render k d V (fun x => concat (fun j => p (x,j)) (n x))

namespace Render

variable {g : X → Graph (Fin d)}

theorem written (h : Render k d V g) : Written k V (fun x => text (g x)) := by
  induction h with
  | nil => exact .const _
  | edge op a b =>
    simp only [text,fields,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact (Written.unary a).append ((Written.unary (.const op.number)).append (Written.unary b))
  | append _ _ ih ig =>
    simp only [text_append]
    exact ih.append ig
  | over hn _ ih =>
    simp only [text_concat]
    exact Written.over hn ih

theorem subst {u : Y → X} (h : Render k d V g) (e : ∀ f, V f → Computes k W (f ∘ u)) :
    Render k d W (g ∘ u) := by
  induction h generalizing Y with
  | nil => exact .nil
  | edge op a b => exact .edge op (a.subst e) (b.subst e)
  | append _ _ ih ig => exact (ih e).append (ig e)
  | @over Z U n p hn _ ih =>
    have he : ∀ f, index U f → Computes k (index W) (f ∘ (fun y : Y × ℕ => (u y.1,y.2))) := by
      rintro f (rfl | ⟨a,ha,rfl⟩)
      · exact .idx
      · exact (e _ ha).fst
    exact .over (hn.subst e) (ih he)

theorem const (G : Graph (Fin d)) : Render k d V (fun _ => G) := by
  induction G with
  | nil => exact .nil
  | cons e l ih => exact (Render.edge (a := fun _ => e.src) (b := fun _ => e.dst)
      e.op (.const _) (.const _)).append ih

end Render
end VASS.Numerical
