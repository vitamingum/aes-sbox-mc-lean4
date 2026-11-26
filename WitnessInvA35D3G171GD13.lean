import AesSboxSlp

/-!
# WitnessInvA35D3G171GD13: Kernel-Verified Inverse AES S-Box SLP (A=35, AD=3, G=171, GD=13)

Inverse AES S-box (A=35, AD=3, G=171, GD=13, XX=136): new minimum gate depth across the entire 103-file NIST usnistgov/Circuits aes-invsbox/ directory (commit 12030e3) at A<=35/AD=3 (GD=13 < 14), strictly dominating aes-invsbox-a35-ad3-g190-gd14 by 19 gates and 1 depth level.

Exact metrics (certified in the Lean 4 kernel with `decide +kernel`, zero `sorry`, zero `native_decide`):
- `#AND (A)`        = 35
- `AND depth (AD)`  = 3
- `#Gates (G)`      = 171 (35 AND + 106 XOR + 30 XNOR; 0 NOT gates)
- `Gate depth (GD)` = 13
- `256/256` exact agreement with FIPS-197 (`aesInvSboxLut` and algebraic `GF(2^8)` `aesInvSboxAlg`).
-/

namespace WitnessInvA35D3G171GD13

open AesSboxMc AesSboxSlp

def aesInvSbox_a35_ad3_g171_gd13 : SlpCircuit where
  gates := [
    ⟨.xor ,   0,   6⟩, -- w8: t1
    ⟨.xor ,   5,   7⟩, -- w9: t2
    ⟨.xor ,   4,   7⟩, -- w10: t3
    ⟨.xor ,   1,   3⟩, -- w11: t4
    ⟨.xor ,   2,   4⟩, -- w12: t5
    ⟨.xor ,   5,   6⟩, -- w13: t6
    ⟨.xnor,   0,   2⟩, -- w14: t7
    ⟨.xor ,   3,   5⟩, -- w15: t8
    ⟨.xor ,   0,   4⟩, -- w16: t9
    ⟨.xor ,  10,   2⟩, -- w17: t10
    ⟨.xor ,  10,   8⟩, -- w18: t11
    ⟨.xor ,   3,   4⟩, -- w19: t12
    ⟨.xor ,  11,   6⟩, -- w20: t13
    ⟨.xor ,  10,   6⟩, -- w21: t14
    ⟨.xor ,  12,   3⟩, -- w22: t15
    ⟨.xor ,  17,   1⟩, -- w23: t16
    ⟨.xor ,  21,   1⟩, -- w24: t17
    ⟨.xnor,  19,  18⟩, -- w25: t18
    ⟨.xor ,   1,   4⟩, -- w26: t19
    ⟨.xor ,  15,   0⟩, -- w27: t20
    ⟨.xor ,  16,  11⟩, -- w28: t21
    ⟨.xnor,  12,   0⟩, -- w29: t22
    ⟨.xor ,  11,   9⟩, -- w30: t23
    ⟨.xnor,  20,   2⟩, -- w31: t24
    ⟨.xor ,  18,  11⟩, -- w32: t25
    ⟨.xor ,  22,   6⟩, -- w33: t26
    ⟨.xor ,  24,   5⟩, -- w34: t27
    ⟨.xnor,  25,   5⟩, -- w35: t28
    ⟨.xor ,  23,   0⟩, -- w36: t29
    ⟨.xor ,   1,   2⟩, -- w37: t30
    ⟨.xnor,  37,  13⟩, -- w38: t31
    ⟨.xor ,  38,   0⟩, -- w39: t32
    ⟨.xor ,   1,  13⟩, -- w40: t33
    ⟨.xor ,   0,  13⟩, -- w41: t34
    ⟨.and ,  17,  16⟩, -- w42: a1
    ⟨.and ,  26,  40⟩, -- w43: a2
    ⟨.and ,  16,  38⟩, -- w44: a3
    ⟨.xor ,  42,  43⟩, -- w45: t35
    ⟨.xor ,  43,  44⟩, -- w46: t36
    ⟨.xor ,  29,  11⟩, -- w47: t37
    ⟨.and ,  17,  18⟩, -- w48: a4
    ⟨.and ,  18,  38⟩, -- w49: a5
    ⟨.and ,  15,  28⟩, -- w50: a6
    ⟨.and ,  23,  29⟩, -- w51: a7
    ⟨.and ,  47,  31⟩, -- w52: a8
    ⟨.and ,  32,  14⟩, -- w53: a9
    ⟨.xor ,  45,  53⟩, -- w54: t38
    ⟨.xor ,  51,  53⟩, -- w55: t39
    ⟨.xor ,  44,  48⟩, -- w56: t40
    ⟨.xor ,  10,  50⟩, -- w57: t41
    ⟨.xor ,  57,  42⟩, -- w58: t42
    ⟨.xor ,  46,  57⟩, -- w59: t43
    ⟨.and ,  19,   8⟩, -- w60: a10
    ⟨.and ,  39,  25⟩, -- w61: a11
    ⟨.xnor,  14,  60⟩, -- w62: t44
    ⟨.xor ,  62,  50⟩, -- w63: t45
    ⟨.xor ,  27,  63⟩, -- w64: t46
    ⟨.xor ,  52,  61⟩, -- w65: t47
    ⟨.xor ,  63,  56⟩, -- w66: t48
    ⟨.xor ,  66,  54⟩, -- w67: t49
    ⟨.xor ,  21,  67⟩, -- w68: t50
    ⟨.xnor,  24,  67⟩, -- w69: t51
    ⟨.xor ,  68,   4⟩, -- w70: t52
    ⟨.xor ,  65,  58⟩, -- w71: t53
    ⟨.xor ,  71,  56⟩, -- w72: t54
    ⟨.xor ,  51,  52⟩, -- w73: t55
    ⟨.xor ,  30,  60⟩, -- w74: t56
    ⟨.xor ,  74,  50⟩, -- w75: t57
    ⟨.xnor,  75,  73⟩, -- w76: t58
    ⟨.xor ,  73,  64⟩, -- w77: t59
    ⟨.xnor,  77,  11⟩, -- w78: t60
    ⟨.xor ,  18,  77⟩, -- w79: t61
    ⟨.xor ,  56,  75⟩, -- w80: t62
    ⟨.xnor,  80,  54⟩, -- w81: t63
    ⟨.xor ,  49,  80⟩, -- w82: t64
    ⟨.xnor,  82,  35⟩, -- w83: t65
    ⟨.xor ,  82,  55⟩, -- w84: t66
    ⟨.xor ,  81,  40⟩, -- w85: t67
    ⟨.xnor,  81,  34⟩, -- w86: t68
    ⟨.xor ,  20,  81⟩, -- w87: t69
    ⟨.and ,  77,  67⟩, -- w88: a12
    ⟨.and ,  69,  78⟩, -- w89: a13
    ⟨.and ,  70,  79⟩, -- w90: a14
    ⟨.xnor,  76,  12⟩, -- w91: t70
    ⟨.xnor,  76,  41⟩, -- w92: t71
    ⟨.xor ,  76,  38⟩, -- w93: t72
    ⟨.xor ,  14,  76⟩, -- w94: t73
    ⟨.xnor,  10,  76⟩, -- w95: t74
    ⟨.xnor,  76,  59⟩, -- w96: t75
    ⟨.and ,  76,  81⟩, -- w97: a15
    ⟨.and ,  86,  93⟩, -- w98: a16
    ⟨.and ,  85,  94⟩, -- w99: a17
    ⟨.xor ,  96,  56⟩, -- w100: t76
    ⟨.xor ,  72,  88⟩, -- w101: t77
    ⟨.xor ,  88,  97⟩, -- w102: t78
    ⟨.and ,  68,  92⟩, -- w103: a18
    ⟨.xor ,  98,  88⟩, -- w104: t79
    ⟨.xor , 102,  84⟩, -- w105: t80
    ⟨.xor ,  89, 103⟩, -- w106: t81
    ⟨.xor ,  71,  98⟩, -- w107: t82
    ⟨.xnor, 107,  99⟩, -- w108: t83
    ⟨.xor , 104, 106⟩, -- w109: t84
    ⟨.xor ,  96,  88⟩, -- w110: t85
    ⟨.xor ,  98, 100⟩, -- w111: t86
    ⟨.xnor, 111,  90⟩, -- w112: t87
    ⟨.xnor, 110, 103⟩, -- w113: t88
    ⟨.xor ,  99, 110⟩, -- w114: t89
    ⟨.xor , 114, 102⟩, -- w115: t90
    ⟨.xnor, 112, 115⟩, -- w116: t91
    ⟨.xor ,  44,  61⟩, -- w117: t92
    ⟨.xnor,  33,  67⟩, -- w118: t93
    ⟨.xor ,  36,  55⟩, -- w119: t94
    ⟨.xor , 117,  49⟩, -- w120: t95
    ⟨.xor , 120,  54⟩, -- w121: t96
    ⟨.xor , 119,  65⟩, -- w122: t97
    ⟨.xor ,  56, 121⟩, -- w123: t98
    ⟨.xnor,  22,  67⟩, -- w124: t99
    ⟨.xnor,  83, 122⟩, -- w125: t100
    ⟨.and , 118,  83⟩, -- w126: a19
    ⟨.xor , 122, 126⟩, -- w127: t101
    ⟨.xor ,  33,  76⟩, -- w128: t102
    ⟨.and , 125,  95⟩, -- w129: a20
    ⟨.and ,  87, 128⟩, -- w130: a21
    ⟨.xor ,  98, 130⟩, -- w131: t103
    ⟨.xor , 121,  97⟩, -- w132: t104
    ⟨.xor , 123, 103⟩, -- w133: t105
    ⟨.xnor, 118,  95⟩, -- w134: t106
    ⟨.and ,  91, 124⟩, -- w135: a22
    ⟨.and , 134, 122⟩, -- w136: a23
    ⟨.xor ,  89, 135⟩, -- w137: t107
    ⟨.xnor, 127, 136⟩, -- w138: t108
    ⟨.xor , 127, 129⟩, -- w139: t109
    ⟨.and , 138, 105⟩, -- w140: a24
    ⟨.xor ,  84, 137⟩, -- w141: t110
    ⟨.and , 138, 109⟩, -- w142: a25
    ⟨.and , 139, 141⟩, -- w143: a26
    ⟨.and , 139, 116⟩, -- w144: a27
    ⟨.xnor, 114, 137⟩, -- w145: t111
    ⟨.xor , 101, 130⟩, -- w146: t112
    ⟨.xnor, 146, 106⟩, -- w147: t113
    ⟨.xor , 107, 130⟩, -- w148: t114
    ⟨.and , 139, 147⟩, -- w149: a28
    ⟨.and , 138, 145⟩, -- w150: a29
    ⟨.xnor, 129, 136⟩, -- w151: t115
    ⟨.xor , 102, 135⟩, -- w152: t116
    ⟨.xor , 132, 103⟩, -- w153: t117
    ⟨.xor ,  90, 152⟩, -- w154: t118
    ⟨.and , 151, 108⟩, -- w155: a30
    ⟨.and , 151, 112⟩, -- w156: a31
    ⟨.and , 151, 113⟩, -- w157: a32
    ⟨.xor , 133, 152⟩, -- w158: t119
    ⟨.xor , 131, 153⟩, -- w159: t120
    ⟨.xnor, 148, 154⟩, -- w160: t121
    ⟨.and , 151, 160⟩, -- w161: a33
    ⟨.and , 139, 158⟩, -- w162: a34
    ⟨.and , 138, 159⟩, -- w163: a35
    ⟨.xor , 162, 163⟩, -- w164: t122
    ⟨.xor , 140, 150⟩, -- w165: t123
    ⟨.xor , 149, 150⟩, -- w166: t124
    ⟨.xor , 155, 163⟩, -- w167: t125
    ⟨.xor , 166, 144⟩, -- w168: y7
    ⟨.xor , 156, 165⟩, -- w169: y4
    ⟨.xor , 161, 164⟩, -- w170: y0
    ⟨.xor , 143, 156⟩, -- w171: t126
    ⟨.xor , 171, 164⟩, -- w172: y3
    ⟨.xor , 171, 166⟩, -- w173: y2
    ⟨.xor , 142, 156⟩, -- w174: t127
    ⟨.xor , 174, 162⟩, -- w175: y5
    ⟨.xor , 143, 157⟩, -- w176: t128
    ⟨.xor , 176, 140⟩, -- w177: y6
    ⟨.xor , 167, 166⟩ -- w178: y1
  ]
  outs := [170, 178, 173, 172, 169, 175, 177, 168]

theorem aesInvSbox_a35_ad3_g171_gd13_cert :
    IsAesInvSboxSlp aesInvSbox_a35_ad3_g171_gd13 35 3 171 13 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel,
   eval_eq_aesInvSboxLut_of_evalAll256 aesInvSbox_a35_ad3_g171_gd13 (by decide +kernel)⟩

theorem aesInvSbox_a35_ad3_g171_gd13_cert_alg :
    ∀ x : BitVec 8, aesInvSbox_a35_ad3_g171_gd13.eval x = aesInvSboxAlg x :=
  aesInvSbox_a35_ad3_g171_gd13_cert.eq_alg

#print axioms aesInvSbox_a35_ad3_g171_gd13_cert

end WitnessInvA35D3G171GD13
