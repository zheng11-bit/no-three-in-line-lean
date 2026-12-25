# Automated Zero-Trust Verification Gate for NoThreeInLine (Lean 4.36.0 + Mathlib)
param(
  [switch]$SkipChecker
)
$ErrorActionPreference = 'Stop'
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
Set-Location $PSScriptRoot\..

Write-Output "=== [1/4] Static scan for sorry / admit / custom axiom (outside comments) ==="
$files = Get-ChildItem -Recurse -File -Filter '*.lean' 'NoThreeInLine'
$files += Get-Item 'NoThreeInLine.lean'
$foundBad = $false
foreach ($f in $files) {
  $text = [System.IO.File]::ReadAllText($f.FullName)
  # Strip /- ... -/ block comments and -- line comments
  $noBlock = [regex]::Replace($text, '/-[\s\S]*?-/', '')
  $lines = $noBlock -split "`n"
  for ($i = 0; $i -lt $lines.Length; $i++) {
    $code = ($lines[$i] -replace '--.*$', '')
    if ($code -match '\b(sorry|admit)\b|^\s*axiom\s+') {
      Write-Output "FORBIDDEN: $($f.FullName):$($i+1): $($lines[$i].Trim())"
      $foundBad = $true
    }
  }
}
if ($foundBad) { exit 1 }
Write-Output "PASS: 0 sorry, 0 admit, 0 custom axiom in code."

Write-Output "=== [2/4] lake build NoThreeInLine ==="
lake build NoThreeInLine
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

if (-not $SkipChecker) {
  Write-Output "=== [3/4] lake env leanchecker NoThreeInLine ==="
  lake env leanchecker NoThreeInLine
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}

Write-Output "=== [4/4] Axiom audit ==="
if (Test-Path 'NoThreeInLine\AxiomAudit.lean') {
  $axOut = lake env lean NoThreeInLine\AxiomAudit.lean 2>&1
  $axOut | ForEach-Object { Write-Output $_ }
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
  if ($axOut -match 'sorryAx') {
    Write-Error "FORBIDDEN: sorryAx detected in AxiomAudit!"
    exit 1
  }
}
Write-Output "ALL GATES PASSED."
