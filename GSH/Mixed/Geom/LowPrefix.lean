module

public import GSH.Mixed.Geom.MixedReceipt

@[expose] public section

/-! A low receiver leaves a literal representative all the
way from its entering prior to the projected receiving gap,
whether the erasure takes place or is skipped. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)} {P : Pins K}

namespace Group.Receiver
variable (recv : Receiver K w Q)
include recv

theorem before_output (ready : Q.run.Ready K w p) :
    Q.last R≤Q.run.output K w p := by
  have := recv.good.right_length
  have := recv.exposed
  have := Nat.le_mul_of_pos_right Q.y recv.good.1.positive
  have := ready.port_trims
  have := K.scales
  omega

theorem step (ready : Q.run.Ready K w p) (enter : p.out≤Q.first R)
    (T : Action α M V) (y : Run α → Prior → D) :
    ∃ v, letters (K.step w T y p Q.run)=part w p.out (Q.first R)++v := by
  have left := (recv.good.before recv.short enter).1
  have right := recv.before_output ready
  have := ready.early
  have := recv.good.bounds
  rw [Control.step_letters T y ready]
  rcases recv.good.either recv.short p with none|all
  · rw [ready.same_edge none,part_append w (by omega) (by omega),
      ←part_append w enter (show Q.first R≤Q.run.output K w p by omega)]
    exact ⟨_,rfl⟩
  have early := (recv.good.before recv.short enter).2
  have shift : part w (Q.run.eraseEnd K w p) (Q.last R) =
      part w (Q.run.input R p) (Q.first R) := by
    let t := Q.run.entry R p
    let d := Q.z*g.period
    have i : t≤Q.x := recv.good.entry enter
    have e : (Q.run.plan K w p).e K=t+d := by
      change t+(Q.run.plan K w p).del K=t+d
      rw [all]
    have bound : Q.x+d≤Q.run.count R := by unfold d;have := recv.good.2;omega
    have := K.wide
    have := g.positive
    have first := recv.good.1.part (x:=t) (m:=Q.x-t) (by omega) (by omega)
    have last := recv.good.1.part (x:=t+d) (m:=Q.x-t) (by omega) (by omega)
    rw [Nat.add_sub_of_le i] at first
    rw [show t+d+(Q.x-t)=Q.x+d by omega] at last
    rw [Run.eraseEnd,e]
    exact last.trans first.symm
  rw [←part_append w early right,shift,←List.append_assoc,part_append w (by omega) left]
  exact ⟨_,rfl⟩

theorem interval (text : t=K.project w T y)
    (pos : K.runs w=l++Q.run::r) (enter : (K.next w .first l).out≤Q.first R) :
    ∃ v, letters t=letters (K.interval w T y .first l (Q.first R))++v := by
  have valid := K.run_valid w
  rw [pos] at valid
  obtain ⟨v,e⟩ := recv.step valid.split.2.ready enter T y
  rw [text,Control.project,pos,Control.interval_append,Tape.letters_append,
    Control.interval_cons,Tape.letters_append,e,Control.interval,Tape.letters_append,
    Tape.letters_plain]
  simp only [Control.interval,letters_append,letters_plain,List.append_assoc]
  exact ⟨_,rfl⟩

theorem view (text : t=K.project w T y) (route : Route P w l (Q.run::r) a (Q.first R) m)
    (enter : (K.next w .first l).out≤a)
    (exit : (K.next w .first (l++m)).out≤Q.first R)
    (guard : CoverLeft R w n a) (fix : c+K.loss w .first l=a) :
    MatchesAt R w t n a c := by
  have valid := route.valid.1.split.1
  have safe := route.on_left guard recv.good rfl rfl
  have live := Nat.le_trans route.join.length
    (show Q.first R≤w.length by have := recv.good.bounds;omega)
  obtain ⟨u,e⟩ := safe.letters valid (Nat.zero_le _) guard.1 enter T y
  obtain ⟨v,f⟩ := recv.interval text route.join.order exit
  have size := valid.interval_length T y enter live
  rw [e,List.length_append,part_length w live] at size
  have start : Prior.first.out=0 := rfl
  rw [route.interval T y exit,e] at f
  exact MatchesAt.from_part f (by omega) live

end Group.Receiver
end
end GSH.Mixed.Geom
