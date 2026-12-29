module

public import GSH.Mixed.Core.CacheFloor

@[expose] public section

/-!
Extract an actual aged post from every successful installation of
a V later than the starting state. Retrieval survives arbitrarily
many prior successful and unsuccessful installation attempts.
-/
set_option autoImplicit false
namespace GSH.Pay.Reporting
open GSH.Recall
variable {I α S : Type} {C : Program I α S} {D : Nat} {H : Reporting C D}
  {L : Limits} {A : Line} {P : Path A} {n q : Nat}
  {entry : Nat → Option (Packet α)} {K : Tape α} {x : S} {b : Award}

def Follows (H : Reporting C D) (L : Limits) (P : Path A)
    (entry : Nat → Option (Packet α)) : Nat → S → Tape α → Prop
  | 0,_,_ => True
  | n+1,x,K =>
    match first L K (C.queue x) with
    | none => True
    | some (_,.stop _) => True
    | some (i,.next y T) => ∃ e, (i,e)∈C.queue x ∧ e.run L K=some (.next y T) ∧
        Segment P entry L (H.time x) (H.time y) e K ∧ Follows H L P entry n y T

theorem recalled (trail : H.Follows L P entry n x K)
    (initial : Full P entry L.d (H.time x) K)
    (original : ∀ i packet, entry i=some packet → A.post i)
    (present : b∈H.log L n x K) (issued : b.issued q)
    (vertical : b.kind=.low) (later : H.time x<q) :
    ∃ j v r, P.Witness L.R L.d j q ∧ entry (P.time j)=some v ∧
      v.target.adjust L (q-j)=some r := by
  induction n generalizing x K with
  | zero => contradiction
  | succ n ih =>
    have hold : ∀ i e, (i,e)∈C.queue x → b ≠ H.note x i := by
      intro i e mem eq
      subst b
      have when := (H.earlier _ _ _ mem issued.2).1
      have := issued.1
      omega
    rw [log] at present
    rw [Follows] at trail
    cases firstOne : first L K (C.queue x) with
    | none => simp [firstOne] at present
    | some p =>
      obtain ⟨i,response⟩ := p
      obtain ⟨e,mem,_⟩ := chosen firstOne
      rw [firstOne] at present trail
      cases response with
      | stop y => exact False.elim (hold _ _ mem (by simpa using present))
      | next y T =>
        have behind : b∈H.log L n y T := (List.mem_cons.mp present).resolve_left (hold _ _ mem)
        obtain ⟨e,good,paid,segment,rest⟩ := trail
        have chain := H.chain L n y T
        have before := (chain.age behind).2
        have when := issued.1
        by_cases farther : H.time y<q
        · exact ih rest (segment.preserve initial paid) behind farther
        have same : q=H.time y := by omega
        subst q
        have cell := chain.begin behind issued
        rw [vertical] at cell
        obtain ⟨changed,regular⟩ := Offer.successor paid
        rw [changed,H.next _ _ _ good regular] at cell
        cases on : e.command.install L (e.incoming L K) with
        | none => simp [on] at cell
        | some child =>
          cases child with
          | h _ => simp [on,Owner.kind] at cell
          | v v a r =>
            obtain ⟨age,witness,raw,adjust⟩ := segment.recalls initial original on
            exact ⟨H.time y-a,v,r,witness,raw,by rw [show H.time y-(H.time y-a)=a by omega]; exact adjust⟩

/-- The same argument works when the warm state already owns an
order. The only auxiliary interval used as its issuer ends at
time x and cannot be the selected later issue. -/
theorem checkpoint (trail : H.Follows L P entry n x K)
    (initial : Full P entry L.d (H.time x) K)
    (original : ∀ i packet, entry i=some packet → A.post i)
    (t : Nat) (start : 0<H.time x) (life : 0<D) (fromHere : H.time x<t) :
    ∃ q, t ≤ q ∧ q ≤ t+2*D ∧
      (H.Free L n x K q ∨
        ∃ a j v r, a∈H.log L n x K ∧ a.issued q ∧ a.kind=.low ∧
          P.Witness L.R L.d j q ∧ entry (P.time j)=some v ∧
          v.target.adjust L (q-j)=some r) := by
  have chain := H.chain L n x K
  obtain ⟨u,lo,hi,ready⟩ := (chain.history start life).checkpoint t
  refine ⟨u,lo,hi,?_⟩
  rcases ready with free | ⟨a,present,issue,kind⟩
  · left
    exact fun bad => free ((chain.active start life (by omega : H.time x ≤ u)).mpr bad)
  · right
    change a ∈ Chain.initial (H.time x)::H.log L n x K at present
    have real := (List.mem_cons.mp present).resolve_left
      (fun eq => by rw [eq] at issue; simp [Award.issued,Chain.initial] at issue)
    obtain ⟨j,v,r,facts⟩ := recalled trail initial original real issue kind (by omega)
    exact ⟨a,j,v,r,real,issue,kind,facts⟩

end GSH.Pay.Reporting
