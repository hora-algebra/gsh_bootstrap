module

public import GSH.Mixed.Geom.Front

@[expose] public section

/-! The low-side onset on a true prefix. Both total words
can be varied beyond the physical cut, without knowing any
of the ultimate status, control or declaration on this run. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k h : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}

namespace Fragment
variable {q' : List (Run α)} (u : Fragment R w w' 0 b)
include u

theorem onset (left : K.runs w=l++F::r) (right : K.runs w'=m++G::q')
    (aligned : F.lo=G.lo) (room : F.lo+g.base≤b)
    (values : SameValues K w y y' 0 b) (T : Action α M V) :
    l=m ∧ K.next w .first l=K.next w' .first m ∧
    K.before w T y .first l F=K.before w' T y' .first m G ∧
    K.onsetTape w T y l F=K.onsetTape w' T y' m G := by
  have := K.margins
  have e := u.before_iff left right aligned (by omega)
  subst m
  have leftValid := K.run_valid w
  have rightValid := K.run_valid w'
  rw [left] at leftValid
  rw [right] at rightValid
  have f := leftValid.split.2.ready
  have g' := rightValid.split.2.ready
  obtain ⟨phase,per⟩ := u.phase f.run g'.run (Nat.zero_le _) aligned (by omega)
  have := f.port_trims
  have := f.run.offset
  have := f.run.small
  obtain ⟨prior,interval⟩ := u.same_interval values leftValid.split.1 (Nat.zero_le _)
    (earlier left room) f.early.1 (by omega) T
  have text : K.before w T y .first l F=K.before w' T y' .first l G := by
    rw [Control.before,Control.before,interval,prior,Run.change_input aligned phase per]
  exact ⟨rfl,prior,text,by rw [Control.onsetTape,Control.onsetTape,text,prior,
    Run.change_front aligned phase per]⟩

theorem corresponding (f : F.Yes R w (2*K.pre)) (room : F.lo+g.base≤b) :
    ∃ G : Run α, G.Yes R w' (2*K.pre) ∧ F.lo=G.lo ∧ F.f=G.f ∧ F.q=G.q := by
  obtain ⟨G,start,per,phase,hi,ok⟩ := u.forward f (.inl rfl) (by omega)
  refine ⟨G,?_,start.symm,phase.symm,per.symm⟩
  by_cases stop : F.hi<b
  · have real := u.yes f (.inl rfl) stop
    have := K.wide
    have := g.positive
    have := real.extent (by omega)
    have eq := Run.Yes.unique (show G.Yes R w' 0 from ⟨ok,Nat.zero_le _⟩) real (by omega)
    exact eq.symm ▸ real
  have := K.margins
  exact Run.support_size ok (by omega)


theorem display (left : K.runs w=l++F::r)
    (active : K.kind (F.count R)≠.passive) (room : F.lo+g.base≤b)
    (values : SameValues K w y y' 0 b) (T : Action α M V) :
    ∃ G : Run α, ∃ r', K.runs w'=l++G::r' ∧ F.lo=G.lo ∧
      K.next w .first l=K.next w' .first l ∧
      K.before w T y .first l F=K.before w' T y' .first l G ∧
      ∃ rest, K.project w T y=K.onsetTape w' T y' l G ++ rest := by
  have f := (K.mem_runs w).mp (show F∈K.runs w by rw [left];simp)
  obtain ⟨G,good,aligned,_⟩ := u.corresponding f room
  obtain ⟨m,r',right⟩ := List.append_of_mem ((K.mem_runs w').mpr good)
  obtain ⟨rfl,prior,before,text⟩ := u.onset left right aligned room values T
  obtain ⟨rest,eq⟩ := Control.onset_prefix T y left active
  exact ⟨G,r',right,aligned,prior,before,rest,by rw [eq,text]⟩

theorem causal (left : K.runs w=l++F::r) (right : K.runs w'=m++G::q')
    (aligned : F.lo=G.lo) (room : F.lo+g.base≤b)
    (values : SameValues K w y y' 0 b) (T : Action α M V)
    (active : K.kind (F.count R)≠.passive) (other : K.kind (G.count R)≠.passive) :
    SamePast (K.project w T y) (K.project w' T y')
      (headAt (K.before w T y .first l F)+80*g.base*F.q) := by
  obtain ⟨_,_,_,eq⟩ := u.onset left right aligned room values T
  obtain ⟨x,one⟩ := Control.onset_prefix T y left active
  obtain ⟨z,two⟩ := Control.onset_prefix T y' right other
  exact ⟨_,x,z,one,by rw [eq,two],Nat.le_of_eq (K.onset_length w T y l F).symm⟩

end Fragment
end
end GSH.Mixed.Geom
