module

public import Chazelle.Core.RestoreDrvMath
public import Chazelle.Core.GranNF

/-!
# Refinement, down phase: locality of the restoration rounds

The restoration rounds at the end of a level (§3.2, Lemma 3.3) add chords only inside regions
with more than `4` exit chords.  Over several rounds, starting from the family `S₀`:

* **`RestLocal M S₀ F`**: every chord of `F` not in `S₀` lies (its part in the domain) in a region
  of `S₀` with more than `4` exit chords;
* `RestInv M S₀ F`: `RestLocal`, and every region of `F` with more than `4` exit chords lies in a
  region of `S₀` with more than `4` exit chords (the invariant of the rounds);
* `restInv_round`: a round (new chords `E`, each splitting well a region of `F` with more than `4`
  exit chords; `RoundData`) keeps the invariant (`Restore.round_classify`: a region after the
  round is an untouched old region with the same exits, or lies in a split region whose exits
  were more);
* `newOK_high`: the chords found by a round of the program (`Restore.NewOK … 4 newL`) split only
  regions with more than `4` exit chords.
-/

namespace Chazelle.Refinement

open Set Chazelle Chazelle.Core Chazelle.Core.Restore
open Chazelle.Merge (exitsIn)
open Chazelle.Chain (regionsIn)

@[expose] public section

variable {M : Model}

/-- **Locality of added chords**: every chord of `F` outside `S₀` lies in a region of `S₀` with
more than `4` exit chords. -/
def RestLocal (M : Model) (S₀ F : Set (Set Point)) : Prop :=
  ∀ c ∈ F, c ∉ S₀ → ∃ R ∈ regionsIn M.D S₀, 4 < (exitsIn M.D S₀ R).ncard ∧ c ∩ M.D ⊆ R

/-- **The invariant of the rounds**: locality, and every region of `F` with more than `4` exit
chords lies in a region of `S₀` with more than `4` exit chords. -/
def RestInv (M : Model) (S₀ F : Set (Set Point)) : Prop :=
  RestLocal M S₀ F ∧
    ∀ U ∈ regionsIn M.D F, 4 < (exitsIn M.D F U).ncard →
      ∃ R ∈ regionsIn M.D S₀, 4 < (exitsIn M.D S₀ R).ncard ∧ U ⊆ R

theorem restInv_refl (S₀ : Set (Set Point)) : RestInv M S₀ S₀ :=
  ⟨fun _ hc hc' => absurd hc hc', fun U hU h4 => ⟨U, hU, h4, subset_rfl⟩⟩

/-- **One round keeps the invariant.** -/
theorem restInv_round (hM : WalkAx M) {S₀ F E : Set (Set Point)} (hF : F ⊆ M.Adm)
    (hfin : F.Finite) (hE : RoundData M F E)
    (hhigh : ∀ e ∈ E, ∀ R ∈ regionsIn M.D F, SplitsWell M F R e → 4 < (exitsIn M.D F R).ncard)
    (hI : RestInv M S₀ F) : RestInv M S₀ (F ∪ E) := by
  obtain ⟨hloc, hreg⟩ := hI
  refine ⟨fun c hc hc0 => ?_, fun U hU h4 => ?_⟩
  · rcases hc with hcF | hcE
    · exact hloc c hcF hc0
    · obtain ⟨R, hR, hw⟩ := hE.split c hcE
      obtain ⟨R₀, hR₀, h4, hRR₀⟩ := hreg R hR (hhigh c hcE R hR hw)
      exact ⟨R₀, hR₀, h4, hw.2.1.trans hRR₀⟩
  · rcases round_classify hM hF hfin hE U hU with ⟨hUF, hex, -⟩ | ⟨R, hR, e, -, -, hUR, -, hlt⟩
    · rw [hex] at h4
      exact hreg U hUF h4
    · obtain ⟨R₀, hR₀, h4', hRR₀⟩ := hreg R hR (by omega)
      exact ⟨R₀, hR₀, h4', hUR.trans hRR₀⟩

/-- The invariant gives locality. -/
theorem RestInv.local {S₀ F : Set (Set Point)} (h : RestInv M S₀ F) : RestLocal M S₀ F := h.1

variable {Q : Polygon} {N : NF} {reg : ℕ → Set Point}

/-- **The chords found by a round of the program split only regions with more than `4` exit
chords.** -/
theorem newOK_high (hM : WalkAx M) (hN : IsNF M Q N) (hregs : NFRegs M Q N reg)
    {newL : List (ℕ × (ℕ × ℕ × ℕ))} (h : NewOK M Q N reg 4 newL) :
    ∀ e ∈ newSet M Q newL, ∀ R ∈ regionsIn M.D (N.F M Q), SplitsWell M (N.F M Q) R e →
      4 < (exitsIn M.D (N.F M Q) R).ncard := by
  obtain ⟨hRC, -, -, hRO⟩ := hregs
  rintro e ⟨p, hp, rfl⟩ R hR hw
  have hr := h.lt hp
  have hgood := h.good p hp
  have hmem : p.1 ∈ newL.map Prod.fst := List.mem_map_of_mem hp
  rw [h.fst, mem_highList] at hmem
  have hdeg : (exitsIn M.D (N.F M Q) (reg p.1)).ncard = degOf N p.1 :=
    Gran.deg_region hN hRC hRO hr
  have hRr : R = reg p.1 :=
    Chain.regionsIn_eq_of_subset hR (hRC.1 _ hr) (inter_nonempty_of_adm hM hgood.2.2.1) hw.2.1
      hgood.2.2.2.2.1
  rw [hRr, hdeg]
  exact hmem.2

end

end Chazelle.Refinement
