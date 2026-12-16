#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH
lean --version
case "${1:-full}" in
  std)
    out=$(mktemp -d)
    trap 'rm -rf "$out"' EXIT
    export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
    cd src
    for mod in Rectangle Switch Deletion History Requests Reroute Coincidence Allowance
    do
      printf '\n%s.lean\n' "$mod"
      lean -DwarningAsError=true -o "$out/$mod.olean" "$mod.lean"
    done
    ;;
  analytic)
    lake build +Analytic
    lake env lean -DwarningAsError=true audit/AuditAnalytic.lean
    ;;
  certificate)
    lake build +Witness.Binding +VerifiedSchedule
    lake env lean -DwarningAsError=true audit/AuditCertificate.lean
    ;;
  full)
    lake build
    lake env lean -DwarningAsError=true audit/Audit.lean
    ;;
  *)
    printf 'Usage: sh check.sh [std|analytic|certificate|full]\n' >&2
    exit 2
    ;;
esac
