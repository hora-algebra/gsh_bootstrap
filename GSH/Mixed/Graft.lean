module

public import GSH.Mixed.Portion

@[expose] public section

/-!
The election after restoration. Positive application times
are local to the suffix. Both successful and missing outcomes
are read by the decision made on the original untrimmed page.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Page
open GSH.Pay GSH.Control GSH.Beacon PacketSpec Avoider Cold
open scoped Classical
noncomputable section
variable {α M D : Type} {d : Nat} {I K U U' V : Type}
variable (L : Limits) (held : Option (Tape K)) (a : Tape K)
variable (B : Page I K U V) (f : U → U')
variable {t x : Geom.Tape α M D d}

theorem election (h : B.Addressed) (ok : ∀ i, B.ledger.valid i → B.legal (x++t) i)
    (n : Nat) (positive : 0<n) :
    first L a
      ((((B.portion L held f x.length).board t).focus (applyAt (x.length+n))).queue) =
      (first L (reserve held a) (B.ledger.focus (applyAt (x.length+n))).queue).map
        (GSH.Pay.push (fun _ => f)) := by
  let b := (B.portion L held f x.length).board t
  let y := applyAt (x.length+n)
  have agree (i : I) (v : GSH.Pay.Answer K U') :
      first L a (b.focus y).queue=some (i,v) ↔
        ∃ u, first L (reserve held a) (B.ledger.focus y).queue=some (i,u) ∧
          u.rename f=v := by
    rw [b.local_iff]
    have e : b.active i y ↔ B.ledger.active i y :=
      B.future L held f h ok _ positive i
    rw [e]
    change (_ ∧ _ ∧ ((applyCache L held (B.ledger.action i)).rename f).run L a=_) ↔ _
    rw [Offer.rename_run,cached,Option.map_eq_some_iff]
    constructor
    · rintro ⟨active,wins,u,r,v⟩
      exact ⟨u,B.ledger.local_iff.mpr ⟨active,wins,r⟩,v⟩

    · rintro ⟨u,p,rfl⟩
      obtain ⟨a,b,g⟩ := B.ledger.local_iff.mp p
      exact ⟨a,b,u,g,rfl⟩
  change first L a (b.focus y).queue =
    (first L (reserve held a) (B.ledger.focus y).queue).map _
  cases e : first L (reserve held a) (B.ledger.focus y).queue with
  | some u =>
    obtain ⟨i,w⟩ := u
    exact (agree i (w.rename f)).mpr ⟨w,e,rfl⟩
  | none =>
    cases v : first L a (b.focus y).queue with
    | none => rfl
    | some z =>
      obtain ⟨i,w⟩ := z
      obtain ⟨u,r,_⟩ := (agree _ _).mp v
      rw [e] at r
      contradiction

end
end GSH.Mixed.Hot.Page

