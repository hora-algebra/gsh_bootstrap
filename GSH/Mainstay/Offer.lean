module

public import GSH.Mainstay.Agreed

@[expose] public section

/-!
The right primary for an agreement carries the actual
displacement obtained after all shortening rules, and
its age at the left-to-right product is genuine.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces Terminal
variable {A M V J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
    {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {π : CountClock.Plan J H S.tag}
    {d z reach Ys width margin x y m : Int}

variable {e : Line C a} {k : First e} {r : Level k}
    {i : Int} {b j : Nat}

open CountClock
variable {q u v : Int} {N : r.System Y c}
    {l l' w : N.Arm} {src : N.Sender} {tgt : N.Receiver}
    {α : k.Opening} {β : k.Closing} {γ : k.Label}
    {Aux : Type}

variable {s : GSH.Sites.Scale} {ρ : Pitch r.plan}
    {δ : Int} {F : Geom.Run A} {P : Area k} {reserve : Nat} {letter : A}
    {witness : Defaults D M V}

open Mixed.Cold
variable {B₁ B₂ : Geom.Group A} {F₁ F₂ : Geom.Run A}
    {p₁ p₂ : Geom.Prior} {a₁ a₂ : Nat} {w₁ w₂ : Word A}

local notation "R₀" => P.chart N reserve letter
local notation "K₀" => P.control N reserve letter



noncomputable def displacement {g : RawScale} {R : Raw A g} (W : Geom.Control R) (F : Geom.Run A) (w : Word A) (p : Geom.Prior) :=
  Geom.clamp (3*g.d) (F.count R-(F.plan W w p).v W)


theorem displacement_eq {g : RawScale} {R : Raw A g} {W : Geom.Control R}
    (h : F₁.Ready W w₁ p₁) :
    (displacement W F₁ w₁ p₁).val=F₁.count R-(F₁.plan W w₁ p₁).v W := by
  apply Geom.clamp_ok
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ h.run.positive) h.good.v_trim

theorem displacement_position {g : RawScale} {R : Raw A g} {W : Geom.Control R}
    (h : F₁.Ready W w₁ p₁) :
    F₁.stop R=F₁.output W w₁ p₁+(displacement W F₁ w₁ p₁).val*F₁.q := by
  rw [displacement_eq h]
  exact F₁.pos_diff R h.good.v_bounds.2.2


theorem agreeing (enough : 9<c) (ready : F₁.Ready K₀ w₁ p₁)
    (wide : 200≤(R₀).top (F₁.count R₀))
    (left : k.Opening) (right : Incidence.Closing D M V) (post : k.post)
    (start : Y → Entrance e.early.d.toNat) (t : Y)
    (inlet : start t=entrance F₁ R₀ p₁) :
    ∃ (l w : N.Arm) (B : Geom.Group A), B.run=F₁ ∧
      Reading.Delivered N (F₁.count R₀) left right post (displacement K₀ F₁ w₁ p₁) t l w ∧
      Agreed P N reserve letter w (B.last R₀) w₁ B p₁ start ∧
      Geom.Group.West K₀ w₁ B (B.first R₀) := by
  have v₀ : 200≤N.s.theta (F₁.count R₀) := by rw [Area.turn] at wide;omega
  obtain ⟨l,w,d⟩ := Reading.deliver N enough _ v₀ left right post (displacement K₀ F₁ w₁ p₁) t
  let B : Geom.Group A := ⟨F₁,(l.face.age N.s).toNat,(w.face.age N.s).toNat,
    (N.s.pads (F₁.count R₀)).toNat⟩
  have f := N.low_width (F₁.count R₀)
  have j := Area.split d.contact ⟨_,_,d.primary⟩ ⟨_,_,d.other⟩ f reserve
  have h : B.Good K₀ w₁ := ⟨ready.run,j.eq⟩
  have p := Area.margins d reserve
  exact ⟨l,w,B,rfl,d,⟨⟨h,rfl,p.2⟩,ready,⟨_,_,d.other⟩,
      ⟨_,_,d.toPair,f,d.contact.equation,by rw [d.chosen];exact inlet⟩⟩,h,rfl,p.1⟩

end
end GSH.Fixture

