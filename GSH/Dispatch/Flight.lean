module

public import GSH.Dispatch.Far

@[expose] public section

/-!
Supply spares from exact or displaced remote arms. Use only
the allowed losses in this particular angular order. Distinct
copies have distinct lifted locations even if the lift depends
on the whole concrete angular tag.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V H : Type} {T : Avoider.Action A M V} {p : Param}
  {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
open Pulse High Scan Pinning PowerTrials
variable {E : Type} {K : Service T p} {P : Config E K.n K.τ}
  {a z x y r ρ δ m : Int} {f h : High.Line A}
namespace Station
variable (S : Station K P) (c : Calls p M V H K.n)
  {i : In p V} {o : Out p M V} {t t' : S.tag} {point : Option H}
variable {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {C : Clock D a₀}
  {J : Instructions D M V} {j : P.J} {family : Family K.n}
  {veto display : Int → Prop} {W : Assembly.Protection S.B veto display}
  {d b u l q κ o : Int} {g : High.Line A} {a₁ : P.B}
  {point₀ : PowerTrials.Point S.B z}
  {draft : S.B.Draft z (.ordinary family) j a₁ u}
  {plan : S.selected c j (shift f x) z family}
open Pilot
variable {role : Physical.Role K.n} {Q : S.tag → Int → Int → Prop}
    {mode : Mode S.B role m} {α v w y' iso : Int}
    {extraDraft : S.B.Draft z role j a₁ o}
    {batch : Pilot.Launch (S.X.atKey j) extraDraft a₀ f m q d x l r v α}
    {s : Fin n} {idx : Fin P.copies}
variable {step : Int} {cost : Nat}

def travel (B : Assembly P A K.k) (L : Orbit.Lamp A)
    (q d x l r w : Int) :=
  Margins B L q d x l r w ∧ l+L.k+q≤x+w ∧ x+w+L.k≤r

def allowed (B : Assembly P A K.k) (L : Orbit.Lamp A) (a : Orbit.Factors L)
    (q d x l r step v : Int) (Q : B.F.Tag → Int → Int → Prop)
    (t : B.F.Tag) (u : Int) :=
  ∃ e, let w := u+e*step
       Pilot.Class B a q x v w ∧ travel B L q d x l r w ∧ Q t u w

theorem flight
    (sel : Orbit.Slot (C.demand (J.requests s) (Clock.limit L q δ)) f g q d l r K.τ v κ)
    (names : S.name j=J.call) (long : S.F.N≤step)
    (batch : Pilot.Launch (S.X.atKey j) extraDraft a₀ f m q d x l r v α)
    (mode : Mode S.B role m) (point₀ : PowerTrials.Point S.B z)
    (W : Assembly.Protection S.B veto display) (offset : Digit P.D α)
    {bad : Fin P.copies → Prop}
    (small : Mix.Small bad cost) (room : cost+reserve n L.k<P.copies)
    (go : ∀ i, ¬bad i → ∀ t u y,
        (Batch.order batch extraDraft mode point₀ W).Issued i t u y →
        (∀ j, veto j → ¬S.B.marked j t.1) → S.B.Aphase t.1=α →
        extraDraft.Region α u → allowed S.B L a₀ q d x l r step v Q t u) :
    many n L.k (fun b => S.readyFar J veto display f g x z m q L role Q s b ∧
      l+L.k+q≤b ∧ b+L.k≤r ∧
      (C.demand (J.requests s) (Clock.limit L q δ)).Passes d 0 f b) := by
  let R := Batch.order batch extraDraft mode point₀ W
  let rel (i : Fin P.copies) (b : Int) := ∃ t u y e, R.Issued i t u y ∧ b=x+(u+e*step)
  apply abundant small room (R:=rel)
  · intro i e
    obtain ⟨t,u,y,req,clean,ph,reg⟩ := Pilot.Launch.all batch mode point₀ W offset i
    obtain ⟨m,legal,⟨safe,left,right⟩,chosen⟩ := go i e t u y req clean ph reg
    exact ⟨_,⟨t,u,y,m,req,rfl⟩,S.far_offered sel names req clean ph legal safe right left chosen⟩
  · rintro i i' _ ⟨t,u,y,e,h,rfl⟩ ⟨t',u',y',e',h',eq⟩
    have := S.F.left h.1.2.2.1
    have := S.F.left h'.1.2.2.1
    have pos := S.F.toFrame.positive
    exact h.injective h' (Assembly.same_lift (e:=e) (f:=e') (S:=step)
      (by omega) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega))

end Station
end
end GSH.Dispatch
