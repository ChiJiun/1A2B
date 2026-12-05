$ErrorActionPreference = 'Stop'
$rdir = $PSScriptRoot
$root = "D:\Code\GitHub Desktop\1A2B"
$stdout = Join-Path $rdir "stdout.log"
"$PID" | Set-Content (Join-Path $rdir "pid.txt")

function Log($msg) {
    $ts = Get-Date -Format "yyyy-MM-dd HH:mm:ss"
    "[$ts] $msg" | Out-File -FilePath $stdout -Append -Encoding utf8
}

$deadline = (Get-Date).AddSeconds(1800)
Log "START job 20261204-2114-B-verify-ab58-59-lower PID=$PID threads=8 timeout=1800s"

$jobs = @(
    @("ab_5_9_d6", "$root\ab-proof\results\ab_5_9\ab_5_9_lower_d6.refute.cert", "verify_lower_ab_5_9_d6.log"),
    @("ab_5_8_d6", "$root\ab-proof\results\ab_5_8\ab_5_8_lower_d6.refute.cert", "verify_lower_ab_5_8_d6.log")
)

$exe = Join-Path $rdir "ab-verifier.exe"
$exitCode = 0
foreach ($j in $jobs) {
    $name = $j[0]; $cert = $j[1]; $logFile = Join-Path $rdir $j[2]
    $remMs = [int](($deadline - (Get-Date)).TotalMilliseconds)
    if ($remMs -le 0) {
        Log "TIMEOUT before $name"
        $exitCode = 124
        break
    }
    Log "RUNNING $name ($cert)"
    $psi = New-Object System.Diagnostics.ProcessStartInfo
    $psi.FileName = $exe
    $psi.Arguments = "verify-lower `"$cert`" --threads 8"
    $psi.UseShellExecute = $false
    $psi.RedirectStandardOutput = $true
    $psi.RedirectStandardError = $true
    $proc = [System.Diagnostics.Process]::Start($psi)
    $outTask = $proc.StandardOutput.ReadToEndAsync()
    $errTask = $proc.StandardError.ReadToEndAsync()
    if (-not $proc.WaitForExit($remMs)) {
        try { $proc.Kill() } catch {}
        Log "TIMEOUT during $name"
        $exitCode = 124
        break
    }
    $out = $outTask.Result
    $err = $errTask.Result
    ($out + $err).TrimEnd() | Out-File -FilePath $logFile -Encoding utf8
    Log "FINISHED $name exit=$($proc.ExitCode): $($out.Trim())"
    if ($err.Trim()) { Log "STDERR ${name}: $($err.Trim())" }
    if ($proc.ExitCode -ne 0) {
        $exitCode = $proc.ExitCode
        break
    }
}

Log "DONE exit=$exitCode"
exit $exitCode
