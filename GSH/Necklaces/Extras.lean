module

public import GSH.Necklaces.Equipment

@[expose] public section

/-!
All the masked small-period extra spare positions, with a
specified condition on their true headers and both guard
reservations. The projection uses only the actual unshifted
cut and signed entry. The two possible shift differences
are allowed to depend on the desired full family.
-/
set_option autoImplicit false
namespace GSH.Necklaces
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch GuardBook GuardScale
variable {A M V P R I J H E : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {h : Nat} {B : Before K D J h}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d u r δ m ℓ : Int}
namespace Equipment
variable (C : Equipment S D Q)
   {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {clock : Clock D a₀}
   {J₀ : Instructions D M V} {role : Physical.Role K.n}
   {veto display : Int → Prop} {Δ : Int → Prop}


def accepted (l : Short Q q g) (x z : Int) (Δ : Int → Prop)
    (pre : Header D M V → Prop) (t : S.tag) (u u' : Int) :=
  Unshifted.ready S C.guard l x z Δ (fun j => pre (C.read j)) t u u'

theorem extras
    (tune : Pilot.Tune G a₀)
    (stretch : Orbit.Stretch L f g q d ℓ r)
    (space : 3*(L.k+q)≤δ) (wide : d≤Clock.trigger δ)
    (mode : PowerTrials.Mode S.B role m) (small : q≤L.Q)
    (v : S.cert f x z q ℓ r m) (ok : S.Outer L q d x ℓ r)
    (pt : PowerTrials.Point S.B z)
    (w : Pinning.Assembly.Protection S.B veto display)
    (room : 82+reserve n L.k<G.copies)
    (l : Short Q q g) (kind : role=.inner ∨ role=.outer) (few : Mix.Small Δ 2)
    (pre : Header D M V → Prop)
    (go : ∀ s v κ, Orbit.Slot (clock.demand (J₀.requests s) (Clock.limit L q δ))
      f g q d ℓ r K.τ v κ → ∃ h, h.call=J₀.call ∧ pre h) :
    Nonempty (clock.Spares J₀.requests f δ d 0
      (S.readyFar J₀ veto display f g x z m q L role (C.accepted l x z Δ pre))) := by
  apply S.unshifted tune stretch space wide mode small v ok pt w room
  intro s v κ slot
  obtain ⟨h,nm,u⟩ := go _ _ _ slot
  obtain ⟨j,e⟩ := C.write h
  have v₀ := Unshifted.station C.guard l S C.small kind few C.rich
    (j:=j) (pre:=fun i => pre (C.read i)) (show pre (C.read j) from e.symm ▸ u) v x z
  obtain ⟨a,d⟩ := v₀
  exact ⟨j,a,(C.command j).trans ((congrArg Header.call e).trans nm),d⟩

end Equipment
end
end GSH.Necklaces

