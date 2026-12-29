module

public import GSH.Mixed.Geom.OwnedBreak

@[expose] public section

/-! Both microscopic references exist throughout the zone
of angular observations. They are forced by the two sides
of the same high window, without any assumptions on the
outside completion. -/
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

variable {G H : Run α} {d k : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}
variable {P : Pins K} {e : Nat} {l' r' : List (Run α)}

variable {p' : Prior} {F' G' : Run α} {t' : Tape α M D g.d}
  {A' : Timeline T R s C L D} {U' : Panel K w' T t'} {z' : Nat}

variable {beginAt origin target width pitch len : Nat} {f : Line α}

open GSH.Mix.Microscopic GSH.Mix.Runs
variable {γ : GSH.Orbit.Lamp α}

theorem bracket {f : Line α} {x a b : Int} (past : γ.right f a)
    (west : a+γ.k≤x) (future : γ.right f b) (east : x≤b) :
    γ.definedAt f x := by
  have prior : γ.left f (a+γ.k) := past
  have witness : ∃ z, -x≤z ∧ γ.left f (-z) :=
    ⟨-(a+γ.k),by omega,by rwa [Int.neg_neg]⟩
  obtain ⟨z,lo,seen,best⟩ := earliest (P:=fun t => γ.left f (-t)) witness
  obtain ⟨t,hi,found,first⟩ := earliest (P:=γ.right f) ⟨b,east,future⟩
  refine ⟨-z,t,⟨seen,by omega,?_⟩,found,hi,?_⟩
  · intro q yes le
    exact Int.le_of_not_gt (fun e => best (-q) (by omega) (by omega)
      (by rwa [Int.neg_neg]))
  exact fun q yes le => Int.le_of_not_gt (fun e => first _ le e yes)

namespace InLane
variable (lane : InLane A K w y beginAt origin i)
include lane

theorem marker (lo : beginAt≤a) (hi : a+g.G≤beginAt+20*g.G)
    (small : γ.Q≤(g.d:Int)) :
    ∃ τ, Next (γ.right (line R.letter (letters A.text))) (K.coord w a) τ ∧
      τ+γ.k+4*(g.d:Int)≤K.coord w (a+g.G) := by
  have straight : Straight K w a (a+g.G) :=
    ⟨Nat.le_trans hi lane.corridor.1,fun x left right =>
      lane.corridor.step lane.text lo left (Nat.le_trans right hi)⟩
  have room : a+4000*g.base*g.d+20*g.d≤a+g.G := by
    have := g.room
    have := g.big
    have := g.thick
    have := Nat.le_mul_of_pos_right g.d (show 0<g.base by omega)
    rw [Nat.mul_comm g.d g.base] at this
    simp only [Nat.mul_assoc] at *
    omega
  exact straight.marker lane.text ((Trial.high_bare lane.offer).inside lo hi) room small

theorem defined {u : Int} (small : γ.Q≤(g.d:Int))
    (lo : i≤u) (hi : u≤i+(g.G:Int)) :
    γ.definedAt (line R.letter (letters A.text)) u := by
  have := lane.band
  have := g.gap
  obtain ⟨p,q,r⟩ := lane.marker (a:=origin-g.G) (by omega) (by omega) small
  obtain ⟨v,w,e⟩ := lane.marker (a:=origin+g.G) (by omega) (by omega) small
  rw [Nat.sub_add_cancel (by omega),lane.atSite] at r
  have := (lane.raw_at (x:=origin+g.G) (by omega) (by omega)).1
  have := w.2.1
  exact bracket q.1 (by omega) w.1 (by omega)

end InLane
end
end GSH.Mixed.Geom
