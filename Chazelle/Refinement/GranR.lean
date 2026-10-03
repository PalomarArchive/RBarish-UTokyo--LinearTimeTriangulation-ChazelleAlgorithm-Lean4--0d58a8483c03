module

public import Chazelle.Core.GranTop
public import Chazelle.Refinement.Alg.Merge

/-!
# Refinement, part 6a: granularity enforcement as contraction

`GranularizeSpec` (WP-F) promises a γ-canonical submap `S' ⊆ S`.  Its proof runs the worklist
algorithm `St.step` (`Core/GranAlgo.lean`), which removes a chord exactly when it is removable
(`Merge.Removable`: the paper's contraction rule, §3.3, p. 510).  Here the proof is re-run with
the contraction chain in the invariant (`Alg.Contracts`):

* `step_contracts`: one worklist step keeps the submap or removes one removable chord;
* `loopR_exec`, `mainR_exec`: `Gran.loop_exec`, `Gran.main_exec` with the chain;
* `GranularizeSpecR`, `granularizeR`, `granularizeR'`: `GranularizeSpec` whose postcondition also
  states `Alg.Contracts M γ (N.F M Q) (N'.F M Q)` (the proof of `Gran.granularize`, verbatim,
  with the stronger result).
-/

namespace Chazelle.Refinement

open Chazelle Chazelle.Core Chazelle.Core.Gran Machine Machine.Stmt Programs SignK

@[expose] public section

/-- **One worklist step contracts**: it keeps the current submap (popping) or removes one chord
that is removable in it. -/
theorem step_contracts {E : Env} {st : St} (hE : E.Good) (h : Inv E st) (htop : 0 < st.top)
    {F₀ : Set (Set Point)} (hC : Alg.Contracts E.M E.γ F₀ (st.F E)) :
    Alg.Contracts E.M E.γ F₀ ((st.step E).F E) := by
  unfold St.step
  split_ifs with hl hdeg hmu
  · exact hC
  · exact hC
  · have hc : st.cur ∈ st.L E := ⟨h.stk _ (by omega), hl⟩
    obtain ⟨P, hs⟩ := h.split hE hc
    have hrem : Merge.Removable E.M.D E.M.weight E.γ (st.F E) (cs E.M E.Q E.N st.cur) := by
      refine (h.removable_iff hE hc hs).2 ⟨?_, ?_⟩
      · push Not at hdeg
        by_cases h3 : 3 ≤ st.deg (st.s0 st.cur)
        · exact Or.inr (hdeg h3)
        · exact Or.inl (by omega)
      · rw [← h.mu_eq hE hc hs]; omega
    rw [rm_F hE h hc]
    exact .step hC hrem
  · exact hC

/-- The initial state holds all chords of the input. -/
theorem st0_F (E : Env) (d : Dm) (m : ℕ → ℕ) : (st0 E d m).F E = E.N.F E.M E.Q := by
  rw [← fam_univ]
  ext x
  simp [St.F, St.L, fam, st0, initSt]

/-- The worklist loop (`loop_exec`), keeping a contraction chain from `F₀`. -/
theorem loopR_exec {P : Polygon} {W : ℕ} {E : Env} {d : Dm} {A₀ : ℕ} {m₀ : ℕ → ℕ} {c : Config}
    {st : St} (hE : E.Good) (hM : MS W E d A₀ m₀ c st) (hI : Inv E st) (hD : DimOK E d W)
    (hA : A₀ ≤ d.b0) (h52 : c.nreg 90052 = 0) {F₀ : Set (Set Point)}
    (hC : Alg.Contracts E.M E.γ F₀ (st.F E)) :
    ∃ c' k st', Exec P W loopStmt c c' k ∧ k ≤ (60 * E.D + 402) * st.meas E + 2 ∧
      MS W E d A₀ m₀ c' st' ∧ Inv E st' ∧ st'.top = 0 ∧
      (∀ r, Bbody r = false → c'.nreg r = c.nreg r) ∧ Alg.Contracts E.M E.γ F₀ (st'.F E) := by
  obtain ⟨c', k, e, ⟨st', hM', hI', h52', hr', hC'⟩, hx, hk⟩ := Exec.whileLtN_bounded (P := P)
    (a := 90052) (b := 90050) (body := bodyStmt)
    (fun c₁ => ∃ st₁, MS W E d A₀ m₀ c₁ st₁ ∧ Inv E st₁ ∧ c₁.nreg 90052 = 0 ∧
      (∀ r, Bbody r = false → c₁.nreg r = c.nreg r) ∧ Alg.Contracts E.M E.γ F₀ (st₁.F E))
    (fun c₁ => c₁.nreg 90050 + (E.D + 1) * c₁.nreg 90051) (60 * E.D + 400)
    (fun _ ⟨_, h, _⟩ => h.wb)
    (fun c₁ ⟨st₁, hM₁, hI₁, h52₁, hr₁, hC₁⟩ ht => by
      have htop : 0 < st₁.top := by rw [h52₁, hM₁.top] at ht; exact ht
      obtain ⟨c₂, k₂, e₂, hk₂, hM₂, F₂⟩ := body_exec (P := P) hE hM₁ hI₁ hD hA htop
      have hI₂ := hI₁.step hE htop
      have hms := measure_step hE hI₁ htop
      refine ⟨c₂, k₂, e₂, ⟨_, hM₂, hI₂, by rw [F₂.1 _ (by decide), h52₁],
        fun r hr => by rw [F₂.1 r hr, hr₁ r hr], step_contracts hE hI₁ htop hC₁⟩, hk₂, ?_⟩
      unfold St.meas at hms
      rw [hM₂.top, hM₂.nlive, hM₁.top, hM₁.nlive]
      exact hms) ⟨st, hM, hI, h52, fun _ _ => rfl, hC⟩
  refine ⟨c', k, st', e, ?_, hM', hI', ?_, hr', hC'⟩
  · rw [hM.top, hM.nlive] at hk
    unfold St.meas
    exact hk
  · rw [h52', hM'.top] at hx; omega


set_option maxHeartbeats 2000000 in
/-- **The main path**, with the contraction chain (`main_exec`). -/
theorem mainR_exec {P : Polygon} {W : ℕ} {c : Config} (hw : WordsBounded W c)
    {MD NFH D γ : ℕ} {M : Model} {N : NF}
    (h0 : c.nreg 90000 = MD) (h1 : c.nreg 90001 = NFH) (h2 : c.nreg 90002 = D)
    (h3 : c.nreg 90003 = γ) (hG : GoodEnv P) (hWh : hostWords P.n ≤ W)
    (hwf : ModelDescWF P (c.nreg ALLOC) c.nmem MD) (hMD : ModelDescAt c.nmem MD (Qof P) M)
    (hGM : GoodModel M) (hNW : NFWithin c.nmem NFH (c.nreg ALLOC) N) (hNF : IsNF M (Qof P) N)
    (hne : (N.F M (Qof P)).Nonempty)
    (hdeg : M.DegLe (N.F M (Qof P)) D) (hsemi : M.Semigranular (N.F M (Qof P)) γ)
    (hroom : c.nreg ALLOC + costMain N.nChords N.arcs.length N.nRegions D ≤ W) :
    ∃ c' k L, Exec P W mainStmt c c' k ∧ k ≤ costMain N.nChords N.arcs.length N.nRegions D ∧
      c'.nreg 90000 = MD ∧ c'.nreg 90002 = D ∧ c'.nreg 90095 = L.length ∧
      L.length ≤ N.nChords ∧
      ChordListAt c'.nmem (c'.nreg 90028) L ∧ c'.nreg 90028 + 3 * L.length ≤ c'.nreg ALLOC ∧
      ChordTriplesOK M (Qof P) L ∧ lset M (Qof P) L ⊆ N.F M (Qof P) ∧
      M.DegLe (lset M (Qof P) L) D ∧ M.Granular (lset M (Qof P) L) γ ∧
      GF (c.nreg ALLOC) c c' k ∧
      Alg.Contracts M γ (N.F M (Qof P)) (lset M (Qof P) L) := by
  obtain ⟨reg, hRC, hCS, -, hRO, -⟩ := hNF.2.2.2
  have hK1 : 1 ≤ N.nChords := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, hi, -⟩ := mem_F_iff.1 hx
    omega
  have hroomI := room_le N.nChords N.arcs.length N.nRegions D
  obtain ⟨c₈, k₈, e₈, hk₈, hMS, hI, hE, hDim, r52, r00, -, r02, -, r10, r13, r28, hal, G₈⟩ :=
    init_exec (P := P) hw h0 h1 h2 h3 hG hWh hwf hMD hGM hNW hNF hRC hCS hRO hne hdeg hsemi
      (by unfold costMain at hroom; omega)
  set E := envOf M P N reg γ D (c.nmem MD) (c.nmem (MD + 3)) with hEd
  set d := dmOf N.nChords N.arcs.length N.nRegions D (c.nreg ALLOC) with hd
  set K := N.nChords with hKd
  -- the worklist
  obtain ⟨c₉, k₉, st', e₉, hk₉, hMS', hI', htop, hR₉, hC'⟩ := loopR_exec (P := P) hE hMS hI
    hDim le_rfl r52 (F₀ := N.F M (Qof P)) (by rw [st0_F]; exact .refl)
  have FS₉ := exec_frameS e₉ wrS_loop
  have G₉ : GF (c.nreg ALLOC) c₈ c₉ k₉ := GF.of_nat e₉ natOnly_loop wrS_loop
    (fun r hr => by
      simp only [Bbody, Bool.or_eq_true, decide_eq_true_eq] at hr
      exact band9_gran (by omega) (by omega))
    (fun a ha => by rw [hMS'.low a ha, hMS.low a ha])
  -- the output
  have hNA := nf_areas hNW
  set CB := c.nmem (NFH + 3) with hCBd
  have hCB : CB + 5 * K ≤ c.nreg ALLOC := by
    have := hNA.2.1 (K - 1) (by omega)
    have e5 : 5 * (K - 1) + 5 = 5 * K := by omega
    omega
  have hd0 : d.b0 = c.nreg ALLOC := rfl
  have hdK : d.K = K := rfl
  have hLB : d.oList + 3 * K = d.oEnd := rfl
  have hoL : K ≤ d.oList := by
    simp only [hd, dmOf, Dm.oList, Dm.oTmp, Dm.oStk, Dm.oPz, Dm.oEg, Dm.oPrv, Dm.oNxt, Dm.oCnt,
      Dm.oEx]
    omega
  have hbase := hDim.base
  have hOE : OutEnv W K CB (c.nreg ALLOC + d.oList) (c.nreg ALLOC) N st'.live c₉ :=
    { r30 := hMS'.cst.bLive
      r19 := hMS'.cst.one
      r21 := hMS'.cst.two
      r10 := by rw [hR₉ _ (by decide), r10]
      hlive := fun u hu => hMS'.enc.live u hu
      hl01 := fun u hu => hI'.live01 u hu
      hrec := fun u hu => by
        have hb := hNA.2.1 u hu
        have hr := (hNW.nfAt.2.2.2.2.2.1 u hu)
        refine ⟨?_, ?_, ?_⟩
        · rw [hMS'.low _ (by omega)]; exact hr.1
        · rw [hMS'.low _ (by omega)]; exact hr.2.1
        · rw [hMS'.low _ (by omega)]; exact hr.2.2.1
      hCB := by omega
      hb0 := by omega
      hW := by omega }
  obtain ⟨c₁₀, k₁₀, e₁₀, hk₁₀, r95, hlist, hmem, FS₁₀⟩ := out_exec (P := P) hMS'.wb hOE
    (by rw [hR₉ _ (by decide), r13]) (by rw [hR₉ _ (by decide), r28])
    (by unfold costMain at hroom; have := dmOf_oEnd N.nChords N.arcs.length N.nRegions D 0; omega)
  have G₁₀ : GF (c.nreg ALLOC) c₉ c₁₀ k₁₀ := GF.of_nat e₁₀ natOnly_out wrS_outStmt
    (fun r hr => by
      simp only [Binit, decide_eq_true_eq] at hr
      exact band9_gran (by omega) (by omega))
    (fun a ha => hmem a (by left; omega))
  have q28 : c₁₀.nreg 90028 = c.nreg ALLOC + d.oList := by
    rw [FS₁₀.1 _ (by decide), hR₉ _ (by decide), r28]
  have qA : c₁₀.nreg ALLOC = c₈.nreg ALLOC := by
    rw [FS₁₀.1 _ (by decide), hR₉ _ (by decide)]
  obtain ⟨hFeq, hok⟩ := outList_ok (st := st') hE
  obtain ⟨hgran, hdg⟩ := hI'.final hE htop
  have hlset : lset M (Qof P) (outList N st'.live K) = st'.F E := hFeq
  have hlen := outList_length_le N st'.live K
  refine ⟨c₁₀, _, outList N st'.live K, .seq e₈ (.seq e₉ e₁₀), ?_, ?_, ?_, r95, hlen,
    by rw [q28]; exact hlist, by rw [q28, qA]; omega, hok, ?_, ?_, ?_,
    (G₈.trans (G₉.trans G₁₀)).mono le_rfl, by rw [hlset]; exact hC'⟩
  · have hm : st0 E d c₈.nmem = initSt E _ _ _ _ := rfl
    have hmeas : (st0 E d c₈.nmem).meas E = K + (D + 1) * K := by
      simp only [St.meas, st0, initSt]; rfl
    have hED : E.D = D := rfl
    rw [hmeas, hED] at hk₉
    unfold costMain
    omega
  · rw [FS₁₀.1 _ (by decide), hR₉ _ (by decide), r00]
  · rw [FS₁₀.1 _ (by decide), hR₉ _ (by decide), r02]
  · rw [hlset]; exact St.F_sub
  · rw [hlset]; exact hdg
  · rw [hlset]; exact hgran



/-- **Granularity enforcement with the contraction chain**: `GranularizeSpec` whose result is
also reached from the input by removals of removable chords (`Alg.Contracts`). -/
def GranularizeSpecR : Prop :=
  ∃ (s : Stmt) (κ : ℕ → ℕ), Meets s granBands
    (fun P W c => GoodEnv P ∧ hostWords P.n ≤ W ∧ 1 ≤ rd c bGran 2 ∧
      ModelDescWF P (c.nreg ALLOC) c.nmem (rd c bGran 0) ∧
      ∃ M N, ModelDescAt c.nmem (rd c bGran 0) (Qof P) M ∧ GoodModel M ∧
        NFWithin c.nmem (rd c bGran 1) (c.nreg ALLOC) N ∧ IsNF M (Qof P) N ∧
        M.DegLe (N.F M (Qof P)) (rd c bGran 2) ∧
        M.Semigranular (N.F M (Qof P)) (rd c bGran 3))
    (fun P c c' => ∀ M N, ModelDescAt c.nmem (rd c bGran 0) (Qof P) M → NFAt c.nmem (rd c bGran 1) N →
      ∃ N', c.nreg ALLOC ≤ rd c' bGran 4 ∧ NFWithin c'.nmem (rd c' bGran 4) (c'.nreg ALLOC) N' ∧
        N'.F M (Qof P) ⊆ N.F M (Qof P) ∧
        IsCanonicalNF M (Qof P) N' (rd c bGran 3) (rd c bGran 2) ∧
        Alg.Contracts M (rd c bGran 3) (N.F M (Qof P)) (N'.F M (Qof P)))
    (fun _ c => κ (rd c bGran 2) *
      (c.nmem (rd c bGran 1) * (Nat.clog 2 (c.nmem (rd c bGran 1)) + 1) + 1))

set_option maxHeartbeats 4000000 in
/-- **WP-F: granularity enforcement**, from the construction of normal forms and the
decomposition, with the contraction chain (`Gran.granularize`). -/
theorem granularizeR (hB : BuildNFSpec) (hD : DecompSpec) : GranularizeSpecR := by
  obtain ⟨sB, κB, hsB⟩ := buildOK_of hB
  obtain ⟨sD, κD, hsD⟩ := decompOK_of hD
  refine ⟨granStmt sB sD, κGran κB κD, ?_⟩
  intro P W c hw ⟨hG, hWh, hD1, hwf, M, N, hMD, hGM, hNW, hNF, hdeg, hsemi⟩ hroom
  beta_reduce at hroom ⊢
  have e0 : rd c bGran 0 = c.nreg 90000 := rfl
  have e1 : rd c bGran 1 = c.nreg 90001 := rfl
  have e2 : rd c bGran 2 = c.nreg 90002 := rfl
  have e3 : rd c bGran 3 = c.nreg 90003 := rfl
  rw [e0] at hwf hMD
  rw [e1] at hNW hroom
  rw [e2] at hdeg hroom
  rw [e3] at hsemi
  rw [e0, e1, e2, e3]
  set MD := c.nreg 90000 with hMDd
  set NFH := c.nreg 90001 with hNFHd
  set D := c.nreg 90002 with hDd
  set γ := c.nreg 90003 with hγd
  have hK : c.nmem NFH = N.nChords := hNW.nfAt.1
  rw [hK] at hroom ⊢
  set K := N.nChords with hKd
  set X := K * (Nat.clog 2 K + 1) + 1 with hXd
  have hX1 : 1 ≤ X := by omega
  have hκ : 12 + κB + κD * (D + 1) ≤ κGran κB κD D := by
    unfold κGran; nlinarith
  have hκX : κGran κB κD D ≤ κGran κB κD D * X := Nat.le_mul_of_pos_right _ hX1
  -- the post-condition, from the result of `bdStmt`
  have post : ∀ (c' : Config) (L : List (ℕ × ℕ × ℕ)) (N' : NF),
      lset M (Qof P) L ⊆ N.F M (Qof P) → M.DegLe (lset M (Qof P) L) D →
      M.Granular (lset M (Qof P) L) γ → c.nreg ALLOC ≤ c'.nreg 90004 →
      NFWithin c'.nmem (c'.nreg 90004) (c'.nreg ALLOC) N' → IsNF M (Qof P) N' →
      N'.F M (Qof P) = lset M (Qof P) L → IsDecomp N' (decDepth D N'.nChords) →
      Alg.Contracts M γ (N.F M (Qof P)) (lset M (Qof P) L) →
      ∀ M₀ N₀, ModelDescAt c.nmem MD (Qof P) M₀ → NFAt c.nmem NFH N₀ →
        ∃ N'', c.nreg ALLOC ≤ rd c' bGran 4 ∧
          NFWithin c'.nmem (rd c' bGran 4) (c'.nreg ALLOC) N'' ∧
          N''.F M₀ (Qof P) ⊆ N₀.F M₀ (Qof P) ∧ IsCanonicalNF M₀ (Qof P) N'' γ D ∧
          Alg.Contracts M₀ γ (N₀.F M₀ (Qof P)) (N''.F M₀ (Qof P)) := by
    intro c' L N' hsub hdg hgr hA hW hN hF hdec hC M₀ N₀ hM₀ hN₀
    have := NFLoc.modelDesc_unique hMD hM₀
    subst this
    have hch := NFLoc.nfAt_chords_eq hNW.nfAt hN₀
    refine ⟨N', hA, hW, ?_, ⟨hN, ?_, ?_, hdec⟩, ?_⟩
    · rw [F_congr hch, hF]; exact hsub
    · rw [hF]; exact hdg
    · rw [hF]; exact hgr
    · rw [F_congr hch, hF]; exact hC
  obtain ⟨c₁, k₁, e₁, hk₁, p19, p10, R₁, rr₁, m₁, rm₁, o₁⟩ :=
    pre_exec (P := P) c hw (le_trans (by unfold hostWords; omega) hWh)
  have w₁ := e₁.wb_right
  have A₁ : c₁.nreg ALLOC = c.nreg ALLOC := R₁ _ (by decide) (by decide)
  have F₁ : Frame {bGran} c c₁ k₁ := frame_of (fun r hr => R₁ r
    (fun h => band9_not (by omega) (by omega) hr) (fun h => band9_not (by omega) (by omega) hr))
    rr₁ m₁ rm₁ o₁ gran_ne_alloc
  rw [← hNFHd, hK] at p10
  have q0 : c₁.nreg 90000 = MD := R₁ _ (by decide) (by decide)
  have q1 : c₁.nreg 90001 = NFH := R₁ _ (by decide) (by decide)
  have q2 : c₁.nreg 90002 = D := R₁ _ (by decide) (by decide)
  have q3 : c₁.nreg 90003 = γ := R₁ _ (by decide) (by decide)
  rcases Nat.lt_or_ge K 1 with hK0 | hK1
  · -- no chords
    have hnil : N.chords = [] :=
      List.eq_nil_of_length_eq_zero (by have h' : N.chords.length = K := rfl; omega)
    have hFe : N.F M (Qof P) = ∅ := by
      ext x; simp [NF.F, hnil]
    have hl : lset M (Qof P) [] = N.F M (Qof P) := by
      rw [hFe]; ext x; simp [lset]
    obtain ⟨c₂, k₂, e₂, hk₂, s95, s28, R₂, rr₂, m₂, rm₂, o₂⟩ := empty_exec (P := P) c₁ w₁
    have F₂ : Frame {bGran} c₁ c₂ k₂ := frame_of (fun r hr => R₂ r
      (fun h => band9_not (by omega) (by omega) hr) (fun h => band9_not (by omega) (by omega) hr))
      rr₂ m₂ rm₂ o₂ gran_ne_alloc
    have A₂ : c₂.nreg ALLOC = c.nreg ALLOC := by rw [R₂ _ (by decide) (by decide), A₁]
    have hm₂ : c₂.nmem = c.nmem := by rw [m₂, m₁]
    obtain ⟨c₃, k₃, e₃, hk₃, ⟨N', hA', hW', hN', hF', hdec'⟩, F₃⟩ := bd_exec (L := []) hsB hsD
      e₂.wb_right hG hWh (by rw [R₂ _ (by decide) (by decide), q0])
      (by rw [R₂ _ (by decide) (by decide), q2]) s28 s95 (by rw [A₂, hm₂]; exact hwf)
      (by rw [hm₂]; exact hMD) hGM (fun i hi => by simp at hi) (by rw [A₂]; simp)
      ⟨by rw [show {c | ∃ x ∈ ([] : List (ℕ × ℕ × ℕ)), c = (recOf x).toSet M (Qof P)} =
          N.F M (Qof P) from hl]; exact hNF.1, List.nodup_nil, fun x hx => by simp at hx,
        fun x hx => by simp at hx⟩
      (by rw [hl]; exact hdeg)
      (by rw [A₂]; unfold costBD; simp; omega)
    have e₁₂ : Exec P W (.ifLtN 90010 90019 emptyS mainStmt) c₁ c₂ (k₂ + 1) :=
      .ifLtN_true (by rw [p10, p19]; omega) e₂
    refine ⟨c₃, _, .seq e₁ (.seq e₁₂ e₃), ?_, ?_, ?_⟩
    · unfold costBD at hk₃; simp at hk₃; omega
    · rw [A₂] at hA'
      exact post c₃ [] N' (by rw [hl]) (by rw [hl]; exact hdeg)
        (by rw [hl]; exact granular_empty hFe hsemi) hA' hW' hN' hF' hdec' (by rw [hl]; exact .refl)
    · exact ((F₁.trans (F₂.mono (le_refl _) (by omega : k₂ ≤ k₂ + 1))).trans F₃).mono
        (by decide) (by omega)
  · -- the worklist
    have hne : (N.F M (Qof P)).Nonempty :=
      ⟨cs M (Qof P) N 0, mem_F_iff.2 ⟨0, by omega, rfl⟩⟩
    have hWA := walkAx_of_goodModel hGM
    have hAr := arcs_le hNF hWA hne
    have hRr := nRegions_eq hNF hWA
    have hct := cost_total (κB := κB) (κD := κD) (D := D) hAr hRr (le_refl K)
    rw [← hXd] at hct
    obtain ⟨c₂, k₂, L, e₂, hk₂, s00, s02, s95, hLK, hlist, hLB, hok, hsub, hdg, hgr, G₂, hC₂⟩ :=
      mainR_exec (P := P) w₁ q0 q1 q2 q3 hG hWh (by rw [A₁, m₁]; exact hwf)
        (by rw [m₁]; exact hMD) hGM (by rw [A₁, m₁]; exact hNW) hNF hne hdeg hsemi
        (by rw [A₁]; nlinarith)
    have hmono : costBD κB κD D L.length ≤ costBD κB κD D K := costBD_mono hLK
    have A₂ := G₂.2.2.2.2.2.2
    have hlow : ∀ a, a < c.nreg ALLOC → c₂.nmem a = c.nmem a := fun a ha => by
      rw [G₂.2.2.1 a (by omega), m₁]
    obtain ⟨hMD₂, hwf₂⟩ := desc_agree' hwf hMD hlow
    obtain ⟨c₃, k₃, e₃, hk₃, ⟨N', hA', hW', hN', hF', hdec'⟩, F₃⟩ := bd_exec hsB hsD
      e₂.wb_right hG hWh s00 s02 rfl s95 (hwf₂.mono (by rw [← A₁]; exact G₂.2.2.2.2.2.1))
      hMD₂ hGM hlist hLB hok hdg (by rw [A₁] at A₂; nlinarith)
    have e₁₂ : Exec P W (.ifLtN 90010 90019 emptyS mainStmt) c₁ c₂ (k₂ + 2) :=
      .ifLtN_false (by rw [p10, p19]; omega) e₂
    have hA₂ : c.nreg ALLOC ≤ c₂.nreg ALLOC := by rw [← A₁]; exact G₂.2.2.2.2.2.1
    refine ⟨c₃, _, .seq e₁ (.seq e₁₂ e₃), ?_, ?_, ?_⟩
    · omega
    · exact post c₃ L N' hsub hdg hgr (le_trans hA₂ hA') hW' hN' hF' hdec' hC₂
    · have F₂ : Frame granBands c₁ c₂ k₂ := GF.frame G₂
      exact ((F₁.trans (F₂.mono (le_refl _) (by omega : k₂ ≤ k₂ + 2))).trans F₃).mono
        (by decide) (by omega)


/-- `granularizeR` with the proved decomposition. -/
theorem granularizeR' (hB : BuildNFSpec) : GranularizeSpecR := granularizeR hB DecR.decomp


end

end Chazelle.Refinement
