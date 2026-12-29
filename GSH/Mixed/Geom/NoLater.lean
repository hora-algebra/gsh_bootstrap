module

public import GSH.Mixed.Geom.LaterRoute

@[expose] public section

/-! No unintended mate through a high receipt, with the
receiving arithmetic isolated in QuietRight. -/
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

namespace Group.Sender
variable (send : Sender K w B)
include send

theorem placed (route : Route P w (l++[B.run]) r (B.last R) b m)
    (guard : CoverRight R w b n₂)
    (left : U.Actual y) (e : U.run=B.run) : U.fromLeft B.y=(K.coord w b:Int) := by
  have pos : K.runs w=l++U.run::(m++r) := by
    rw [route.join.order];simp [List.append_assoc,e]
  have eq := route.join.sender (left.from_head pos) send.good e rfl
  rw [Panel.fromLeft,e,eq,send.spot route guard]

theorem impossible (test : RightTest P w b) (link : ToHigh K w B b)
    (guard : CoverRight R w b n₂) (room : b+3*g.d<n₂) (safe : QuietRight K w b)
    (left : U.Actual y) (e : U.run=B.run)
    (right : Z.Actual y) (active : Z.frame.kind≠.passive) (after : U.stop≤Z.start) :
    U.fromLeft B.y<Z.nominalStart := by
  obtain ⟨l,r,m,route⟩ := send.route test link
  rw [send.placed route guard left e]
  apply Int.lt_of_not_ge
  intro reach
  have mem := (K.mem_runs w).mpr Z.ok.run
  rw [route.join.order] at mem
  rcases List.mem_append.mp mem with earlier|later
  · rcases List.mem_append.mp earlier with prior|middle
    · have pos : K.runs w=l++U.run::(m++r) := by
        rw [route.join.order];simp [List.append_assoc,e]
      have atU := left.from_head pos
      have := send.long e
      have := U.geometry
      have := K.scales
      have := g.positive
      rcases List.mem_append.mp prior with earlier|self
      · have := right.date_le pos earlier
        rw [←atU.fromPrior] at this
        have enter : Z.date≤U.first := Nat.le_trans this U.ok.early.1
        have := K.coord_mono w enter
        have := left.coords
        have := right.coords
        have := Z.bounds
        omega
      have eq : Z.run=U.run := by simpa [e] using self
      have := right.same_run left eq
      subst Z
      omega
    exact active (route.passive send safe middle)
  have near := route.near send guard room right later reach
  exact active (safe.short Z.ok.run near.1 near.2)

end Group.Sender
end
end GSH.Mixed.Geom
