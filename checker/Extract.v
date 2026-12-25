From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt List.
From LeTaureau Require Import Programmes.
From LeTaureau Require Import Model Checker.
Extraction Language OCaml.
Extraction "model.ml" perform actual actregs knows part_okb inorder earlyb exact_partb back_operandsb valuations finishedb orders accs outmem wofun
  enc projs dd onerep fits_exp complete lacks ccnt crel relfind storeof samesig tiedb tyof ty0 is_load executes icells wcells partwill.
