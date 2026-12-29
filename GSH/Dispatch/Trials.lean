module

public import GSH.Dispatch.Stretch

@[expose] public section

/-!
Complete ordinary choice on a real arc for any admitted
address program. The number of spares, all their requests,
the eligible guard information and the veto lists are
fixed before the trials. The long-prefix prohibition is
a subsequent test that can invoke an extra family.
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

theorem trials
    (clean : c.mark=none) (C : Clock D a₀) (tune : Pilot.Tune P a₀)
    (room : S.Room L f x d δ) (J : Instructions D M V)
    (key : ∃ j, S.name j=J.call)
    (point : PowerTrials.Point S.B z)
    (vetoed : Mix.Small veto P.K) {n₀ : Nat}
    (view : Mix.Small display n₀) (fits : n₀*n₀≤P.fix)
    (enough : (L.k+3*L.b+1).toNat+reserve n L.k<P.copies)
    (guard : P.B) (phase : Int) :
    ∃ family : Family K.n, Nonempty
      (C.Spares J.requests f δ d L.m (S.initial c J.call f x z family veto display)) := by
  obtain ⟨j,e⟩ := key
  obtain ⟨family,⟨plan⟩⟩ := S.selection c clean j (shift f x) z
  obtain ⟨draft⟩ := S.B.prepare z (.ordinary family) j guard phase
  obtain ⟨w⟩ := S.B.protect vetoed view fits
  refine ⟨family,?_⟩
  cases use : family.late with
  | false =>
    refine S.active c tune room.pd room.narrow plan draft point w e use ?_ (by omega)
    intro tag y ok
    obtain ⟨early,late,_⟩ := S.F.left ok
    exact ⟨by omega,by omega⟩
  | true =>
    obtain ⟨q,g,l,r,h,space,wide,collar⟩ := S.periodic c room plan use
    exact S.late c tune h space wide plan draft point w e (fun _ _ => collar _) enough

end Station
end
end GSH.Dispatch
