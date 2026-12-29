module

public import GSH.GuardBook.Summary

@[expose] public section

/-!
The code alphabet and the supply of ordinary, outer, and
positive requests are specified independently of the concrete
inner module. Only its actual address positions use that
module's type of tags.
-/
set_option autoImplicit false
namespace GSH.GuardBook
noncomputable section
open Classical
variable {A P R I : Type} {x y z u v h : Int}
variable {s : Scale} {i : I} {a : A} {p : P} {o : R}
open Pack
variable {m n : Key A P R I} {d l r : Vec (Place A P R I)}


theorem sum (a : Listed A) (b : Listed P) : Listed (A ⊕ P) := by
  obtain ⟨l,t⟩ := a
  obtain ⟨r,u⟩ := b
  refine ⟨l.map Sum.inl ++ r.map Sum.inr,?_⟩
  rintro (x|y)
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,t x,rfl⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y,u y,rfl⟩))

theorem codes (s : Scale) : Listed (Code s) := by
  let f (u : Code s) : Fin (2*s.b).toNat :=
    ⟨(u.val+s.b).toNat,by have := u.property;unfold Signed at this;omega⟩
  apply Stages.listed_inj (Listed.fin _) f
  intro x y h
  have a := x.property
  have b := y.property
  have v : (x.val+s.b).toNat=(y.val+s.b).toNat := congrArg Fin.val h
  unfold Signed at *
  exact Subtype.ext (by omega)

structure Schema (A P R : Type) extends Scale where
  lamps : Listed A
  phases : Listed P
  outputs : Listed R

namespace Schema
variable (w : Schema A P R)
include w

theorem params : Listed (Params A P) := by
  apply Stages.listed_inj ((w.lamps.prod w.phases).opt.prod
    (Multiple.bools.prod ((Listed.fin 20).prod (Listed.fin 1000))))
    (fun t => (t.lamp,t.plain,t.knob,t.index))
  rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩;simp

theorem basic : Listed (Basic A P R) := by
  have one : Listed Unit := ⟨[()],by simp⟩
  exact w.lamps.prod (sum one (sum (w.outputs.prod w.outputs) w.phases))

abbrev C := Summary w.toScale A P R

theorem aux : Listed w.C :=
  Stages.listed_pi w.basic (fun _ => codes w.toScale)

theorem places (j : Stages.Part) : Listed (Place A P R j.T) :=
  sum w.basic (w.lamps.prod (Stages.listed_pi (sum j.tags (Listed.fin _)) (fun _ => Listed.fin _)))

def block (j : Stages.Part) :=
  LowPulse.Block.uniform w.b w.bp (w.places j)

theorem radix (j : Stages.Part) (i : Place A P R j.T) :
    (w.block j).B i=w.b := rfl

end Schema
end
end GSH.GuardBook

