module

public import GSH.Incidence.Named

@[expose] public section

/-!
Commutation of the high computation, including the stamp
correction, with actual instantiation of directed starts.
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
open Cold
variable {Y : Type} {d i j : Nat} {w : Geom.Tape A M Y d}
    (u : A)
variable {J : Type} (g : H → Option J)

def Calls.redirect (c : Calls p M V H n) : Calls p M V J n :=
  ⟨c.mark.map (readdress g),renameProbe g c.informed,renameProbe g c.terminal⟩

theorem same_angular (d : Physical.Pair K.n E) (a : High.Vector M K.n) (v : Flags K.n) :
    S.G.recorded (S.combine (H:=J)) d a v =
      (S.G.recorded (S.combine (H:=H)) d a v).map (readdress g) := by
  rcases d with _|⟨i,j⟩
  · rfl
  unfold Core.recorded
  simp only [Pulse.filter]
  split <;> rfl

theorem same_screen (a : High.Vector M K.n) (v : Flags K.n) :
    (S.screen (c.redirect g) z).rule a v =
      ((S.screen c z).rule a v).map (readdress g) := by
  simp only [Decision.rule,screen,Calls.redirect,arrange,prior,Option.map_or,
    remap_extra,S.same_angular g]

theorem same_result : S.result (c.redirect g) f z r=renameAnswer g (S.result c f z r) := by
  simp only [result,Core.out,evalAt,Pulse.actual]
  rw [remap_local g _ (S.screen c z).rule _ (S.same_screen c g)]
  rfl

theorem redirect (v : M) :
    S.issued (c.redirect g) f z r v=(S.issued c f z r v).redirect g := by
  rw [issued,issued,S.same_result c g,remap_settle]

theorem redirect_inspect :
    S.inspect u w i j (c.redirect g) z=(S.inspect u w i j c z).redirect g := by
  have e : S.words u w i j (c.redirect g) z=renameAnswer g (S.words u w i j c z) := by
    rw [words,words,sample,sample,localRead,localRead,S.same_result c g];rfl
  rw [inspect,inspect,e,remap_settle]

end Station
end
end GSH.Dispatch
