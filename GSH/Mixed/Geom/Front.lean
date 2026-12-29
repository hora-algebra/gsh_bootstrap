module

public import GSH.Mixed.Geom.ReadStream

@[expose] public section

/-! The literal front of a possible nonempty occurrence.
All information used here precedes its undecided declaration. -/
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

namespace Run
variable (R) (F : Run α) (p : Prior) (M D : Type)

def front : Tape α M D g.d :=
  [.input (clamp g.d F.q) (F.phase R) (clamp (3*g.d) (F.entry R p*F.q))] ++
    plain (power (F.template R) (80*g.base))

theorem front_length : headAt (F.front R p M D)=80*g.base*F.q := by
  simp only [front,headAt,letters_append,letters_plain,
    show letters ([Symbol.input (clamp g.d F.q) (F.phase R)
      (clamp (3*g.d) (F.entry R p*F.q))] : Tape α M D g.d)=[] from rfl,
    List.nil_append, Frame.power_length,template_length]

variable {R F p M D}

theorem Ready.opens (good : F.Ready K w p) (active : K.kind (F.count R)≠.passive)
    (T : Action α M V) (z : D) :
    ∃ rest, (F.frame K w p T z).emit=F.front R p M D++rest := by
  have length := (good.good.retained active).1
  let n := (F.plan K w p).copies K - 80*g.base
  have e : (F.plan K w p).copies K=80*g.base+n := by unfold n;omega
  refine ⟨plain (power (F.template R) n)++[(F.frame K w p T z).closing],?_⟩
  rw [((good.admissible (T:=T) (y:=z)).pure active).2,good.writing,e,power_add,plain_append]
  simp only [front,List.append_assoc]
  rfl

theorem change_front (lo : F.lo=G.lo) (phase : F.f=G.f) (per : F.q=G.q)
    (R : Raw α g) (p : Prior) (M D : Type) :
    F.front R p M D=G.front R p M D := by
  have e : F.phase R=G.phase R := by funext i; simp [Run.phase,phase,per]
  simp only [front,e,template,entry,start,phase,per,lo]

theorem change_input (lo : F.lo=G.lo) (phase : F.f=G.f) (per : F.q=G.q)
    (R : Raw α g) (p : Prior) : F.input R p=G.input R p := by
  simp only [input,pos,entry,start,phase,per,lo]

end Run

namespace Control
variable (K : Control R) (w : Word α) (T : Action α M V) (y : Run α → Prior → D)
  (l : List (Run α)) (F : Run α)

def onsetTape := K.before w T y .first l F ++ F.front R (K.next w .first l) M D

theorem onset_length :
    headAt (K.onsetTape w T y l F) = headAt (K.before w T y .first l F) + 80*g.base*F.q := by
  rw [onsetTape,headAt,letters_append,List.length_append,←headAt,←headAt,F.front_length]

variable {K w l F}

theorem onset_prefix (split : K.runs w=l++F::r)
    (active : K.kind (F.count R)≠.passive) :
    ∃ rest, K.project w T y=K.onsetTape w T y l F ++ rest := by
  have valid := K.run_valid w
  rw [split] at valid
  obtain ⟨first,eq⟩ := valid.split.2.ready.opens active T (y F (K.next w .first l))
  refine ⟨first++K.interval w T y (F.after K w (K.next w .first l)) r w.length,?_⟩
  rw [project,split,K.panel_eq]
  simp only [onsetTape,eq,List.append_assoc]

end Control
end
end GSH.Mixed.Geom
